/* =====================================================================
   HMGRANITOS GPS — cadastro.js
   Cadastro de motoristas e viaturas (tabelas "motoristas" e "viaturas").
   - Alimenta o autocompletar e valida o nome/matrícula nos lançamentos.
   - A marca vem da matrícula.
   - Painel "Cadastro" no separador Dados (adicionar, editar, ativar/inativar).
   - Migração única dos nomes/matrículas antigos (mapeamento_aprovado.json),
     sem apagar nada: o valor original fica em driverOrig / truckOrig / brandOrig.
   Os dados vivem no localStorage (HM_MOTORISTAS_DB, HM_VIATURAS_DB) e o sync.js
   leva-os para o Supabase, tal como as viagens.
   ===================================================================== */
(function () {
  'use strict';
  var KM = 'HM_MOTORISTAS_DB', KV = 'HM_VIATURAS_DB';
  var PLATE_RE = /^[A-Z]{2,3}-\d{2}-\d{2}-[A-Z]{2}$/;
  var mot = [], via = [], view = 'm';

  /* ---------- utilitários ---------- */
  function $(id) { return document.getElementById(id); }
  function N(s) { return s ? String(s).trim().toUpperCase() : ''; }
  function clean(s) { return String(s || '').replace(/\s+/g, ' ').trim(); }
  function esc(s) { return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]; }); }
  function uid() { return window.hmUuid ? window.hmUuid() : 'xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx'.replace(/[xy]/g, function (c) { var r = Math.random() * 16 | 0; return (c === 'x' ? r : (r & 3 | 8)).toString(16); }); }
  function rd(k) { try { var a = JSON.parse(localStorage.getItem(k) || '[]'); return Array.isArray(a) ? a : []; } catch (e) { return []; } }
  function wr(k, a) { localStorage.setItem(k, JSON.stringify(a)); }
  function toast(m, t) { if (typeof showToast === 'function') showToast(m, t); else alert(m); }
  function getDb() { try { return db; } catch (e) { return []; } }
  function normPlate(s) {
    s = String(s || '').toUpperCase().trim();
    var c = s.replace(/[^A-Z0-9]/g, ''), m = c.match(/^([A-Z]{2,3})(\d{2})(\d{2})([A-Z]{2})$/);
    return m ? m[1] + '-' + m[2] + '-' + m[3] + '-' + m[4] : s;
  }
  /* ---------- semelhança (evita duplicados por engano) ---------- */
  var STOP = { DA: 1, DE: 1, DO: 1, DOS: 1, DAS: 1, E: 1 };
  function strip(s) { return String(s || '').normalize('NFD').replace(/[\u0300-\u036f]/g, '').toUpperCase().replace(/[^A-Z0-9 ]/g, ' ').replace(/\s+/g, ' ').trim(); }
  function toks(s) { return strip(s).split(' ').filter(function (t) { return t && !STOP[t]; }); }
  function lev(a, b) {
    var m = a.length, n = b.length, i, j, p = [], c;
    if (!m) return n; if (!n) return m;
    for (j = 0; j <= n; j++) p[j] = j;
    for (i = 1; i <= m; i++) {
      var prev = p[0]; p[0] = i;
      for (j = 1; j <= n; j++) { c = p[j]; p[j] = Math.min(p[j] + 1, p[j - 1] + 1, prev + (a[i - 1] === b[j - 1] ? 0 : 1)); prev = c; }
    }
    return p[n];
  }
  function sim(a, b) { var m = Math.max(a.length, b.length); return m ? 1 - lev(a, b) / m : 1; }
  /* 0 = nada a ver; senão 0.85..1. Todas as palavras do nome mais curto têm de existir (com pequenos erros) no mais longo. */
  function nameSim(a, b) {
    var A = toks(a), B = toks(b);
    if (!A.length || !B.length) return 0;
    var sh = A.length <= B.length ? A : B, lg = A.length <= B.length ? B : A, used = {}, tot = 0;
    if (sh.length < 2 && strip(a) !== strip(b)) return 0;
    for (var i = 0; i < sh.length; i++) {
      var best = 0, bj = -1;
      for (var j = 0; j < lg.length; j++) if (!used[j]) { var x = sim(sh[i], lg[j]); if (x > best) { best = x; bj = j; } }
      if (best < 0.8) return 0;
      used[bj] = 1; tot += best;
    }
    var sc = tot / sh.length;
    return sc >= 0.85 ? sc : 0;
  }
  function similarMot(nome) {
    return mot.map(function (m) { return { m: m, s: nameSim(nome, m.nome) }; })
      .filter(function (x) { return x.s > 0; })
      .sort(function (a, b) { return (ativo(b.m) - ativo(a.m)) || (b.s - a.s); })
      .slice(0, 3).map(function (x) { return x.m; });
  }
  function plateKey(p) { return String(p || '').toUpperCase().replace(/[^A-Z0-9]/g, '').replace(/^LDA/, 'LD'); }
  function similarVia(p) {
    var k = plateKey(p);
    return via.filter(function (v) { var k2 = plateKey(v.matricula); return v.matricula !== p && (k2 === k || lev(k, k2) <= 1); })
      .sort(function (a, b) { return (ativo(b) - ativo(a)); }).slice(0, 3);
  }
  function descVia(v) { var m = motById(v.motoristaId); return v.matricula + ' (' + (v.marca || '?') + (m ? ' · ' + m.nome : '') + (ativo(v) ? '' : ' · INATIVA') + ')'; }
  function escolherSimilarMot(nome) {
    var c = similarMot(nome);
    for (var i = 0; i < c.length; i++) {
      if (!confirm('Já existe um motorista parecido no cadastro:\n\n' + c[i].nome + (ativo(c[i]) ? '' : '  (INATIVO)') + '\n\nÉ o mesmo motorista?\n\nOK = sim, usar este\nCancelar = não, é outra pessoa')) continue;
      if (!ativo(c[i])) {
        if (!confirm(c[i].nome + ' está INATIVO.\n\nReativar este motorista?')) continue;
        c[i].estado = 'ATIVO'; save(); refresh();
      }
      return c[i];
    }
    return null;
  }
  function escolherSimilarVia(p) {
    var c = similarVia(p);
    for (var i = 0; i < c.length; i++) {
      if (!confirm('A matrícula ' + p + ' não existe, mas há uma parecida:\n\n' + descVia(c[i]) + '\n\nQuerias dizer esta?\n\nOK = sim, usar esta\nCancelar = não, é outra viatura')) continue;
      if (!ativo(c[i])) { alert('Essa viatura está INATIVA. Ativa-a em Dados › Cadastro se voltou a circular.'); return null; }
      return c[i];
    }
    return null;
  }
  function load() { mot = rd(KM); via = rd(KV); }
  function ativo(x) { return x.estado !== 'INATIVO'; }
  function motByName(n) { n = N(n); for (var i = 0; i < mot.length; i++) if (N(mot[i].nome) === n) return mot[i]; return null; }
  function motById(id) { for (var i = 0; i < mot.length; i++) if (mot[i].id === id) return mot[i]; return null; }
  function viaByPlate(p) { p = normPlate(p); for (var i = 0; i < via.length; i++) if (via[i].matricula === p) return via[i]; return null; }
  function viaOf(m) { for (var i = 0; i < via.length; i++) if (via[i].motoristaId === m.id && ativo(via[i])) return via[i]; return null; }
  function byNome(a, b) { return String(a.nome).localeCompare(String(b.nome), 'pt'); }
  function save() { wr(KM, mot); wr(KV, via); }

  /* ---------- ligação ao resto da app ---------- */
  function refresh() {
    load();
    var act = mot.filter(ativo);
    try {
      /* DRIVERS é a lista do autocompletar (declarada no index.html) */
      DRIVERS = act.length ? act.map(function (m) { return N(m.nome); }).sort(function (a, b) { return a.localeCompare(b, 'pt'); })
        : Object.keys(getDb().reduce(function (o, r) { if (r.driver) o[r.driver] = 1; return o; }, {})).sort();
    } catch (e) { /* app ainda não arrancou */ }
    fillTrucks(); fillBrands();
    if ($('cadPanel')) renderPanel();
  }
  function fillTrucks() {
    var dl = $('dlTrucks');
    if (!dl) { dl = document.createElement('datalist'); dl.id = 'dlTrucks'; document.body.appendChild(dl); }
    dl.innerHTML = via.filter(ativo).sort(function (a, b) { return a.matricula.localeCompare(b.matricula); }).map(function (v) {
      var m = motById(v.motoristaId);
      return '<option value="' + esc(v.matricula) + '">' + esc((v.marca || '') + (m ? ' · ' + m.nome : '')) + '</option>';
    }).join('');
    ['inTruck', 'm-truck'].forEach(function (id) { var e = $(id); if (e && !e.getAttribute('list')) e.setAttribute('list', 'dlTrucks'); });
  }
  function ensureOption(sel, val) {
    if (!sel || !val) return;
    for (var i = 0; i < sel.options.length; i++) if ((sel.options[i].value || sel.options[i].text) === val) return;
    var o = document.createElement('option'); o.value = val; o.textContent = val; sel.appendChild(o);
  }
  function fillBrands() {
    var marcas = {};
    via.forEach(function (v) { if (v.marca) marcas[N(v.marca)] = 1; });
    ['inBrand', 'm-brand', 'fBrand', 'execBrand', 'mediasBrand', 'ceoBrand'].forEach(function (id) {
      var s = $(id); if (!s) return;
      Object.keys(marcas).sort().forEach(function (m) { ensureOption(s, m); });
    });
  }

  /* ---------- novo motorista / nova viatura (com confirmação) ---------- */
  function novoMotorista(sugestao) {
    var nome = prompt('Nome COMPLETO do novo motorista:', sugestao || '');
    if (nome == null) return null;
    nome = clean(nome);
    if (nome.split(' ').length < 2) { alert('Escreve o nome completo (nome e apelido).'); return null; }
    var ja = motByName(nome); if (ja) { alert('Já existe um motorista com esse nome.'); return ativo(ja) ? ja : null; }
    var sg = escolherSimilarMot(nome); if (sg) return sg;
    if (!confirm('Criar o motorista:\n\n' + nome + '\n\nO nome está certo?')) return null;
    var m = { id: uid(), nome: nome, telefone: '', estado: 'ATIVO' };
    mot.push(m); save(); refresh(); toast('Motorista criado: ' + nome); return m;
  }
  function novaViatura(sugestao, marcaSug) {
    var p = prompt('Matrícula da nova viatura (ex.: LDA-88-65-AR):', sugestao || '');
    if (p == null) return null;
    p = normPlate(p);
    if (!PLATE_RE.test(p)) { alert('Matrícula inválida. Formato: LD-00-00-AA ou LDA-00-00-AA.'); return null; }
    if (viaByPlate(p)) { alert('Essa matrícula já existe no cadastro.'); return null; }
    var par = similarVia(p);
    if (par.length && !confirm('Já existe uma matrícula parecida:\n\n' + par.map(descVia).join('\n') + '\n\nTens a certeza de que ' + p + ' é outra viatura?\n\nOK = sim, criar mesmo assim\nCancelar = não criar')) return null;
    var marca = prompt('Marca (ex.: SINOTRUK, VOLVO, MAN):', marcaSug || '');
    if (marca == null) return null;
    marca = N(clean(marca));
    if (!marca) { alert('Indica a marca.'); return null; }
    if (!confirm('Criar a viatura:\n\n' + p + ' · ' + marca + '\n\nEstá certo?')) return null;
    var v = { id: uid(), matricula: p, marca: marca, ni: '', categoria: '', motoristaId: '', estado: 'ATIVO' };
    via.push(v); save(); refresh(); toast('Viatura criada: ' + p); return v;
  }

  /* ---------- validação dos formulários ---------- */
  function bad(el, msg) {
    if (el) { el.style.borderColor = '#ef4444'; el.focus(); var f = function () { el.style.borderColor = ''; el.removeEventListener('input', f); }; el.addEventListener('input', f); }
    toast(msg, 'error'); return false;
  }
  /* rec = registo existente (edição): valores antigos que não mudaram continuam aceites */
  function validarCad(idD, idT, idB, rec) {
    load();
    var eD = $(idD), eT = $(idT), eB = $(idB);
    if (!mot.length && !via.length) { return true; }       // cadastro ainda não chegou a este dispositivo: não bloqueia
    var d = N(eD && eD.value), t = eT ? normPlate(eT.value) : '';
    if (mot.length && d) {
      var m = motByName(d);
      if (!m && !(rec && N(rec.driver) === d)) {
        m = escolherSimilarMot(d);                       // 1.ª camada: "querias dizer…?"
        if (m) eD.value = N(m.nome);
        else if (confirm('"' + d + '" não existe no cadastro de motoristas.\n\nQueres criá-lo agora?')) {
          m = novoMotorista(d); if (!m) return bad(eD, 'Motorista não criado.');
          eD.value = N(m.nome);
        } else return bad(eD, 'Escolhe um motorista da lista.');
      }
      if (m && !ativo(m) && !(rec && N(rec.driver) === N(m.nome))) return bad(eD, 'Motorista INATIVO: ' + m.nome + '. Ativa-o no cadastro (Dados) se voltou.');
    }
    if (via.length) {
      if (!t && !rec) return bad(eT, 'Indica a matrícula.');
      if (t) {
        var v = viaByPlate(t);
        if (!v && !(rec && rec.truck === t)) {
          if (!PLATE_RE.test(t)) return bad(eT, 'Matrícula inválida: ' + t + ' (formato LD-00-00-AA ou LDA-00-00-AA).');
          v = escolherSimilarVia(t);                     // 1.ª camada: "querias dizer…?"
          if (!v) if (confirm('A matrícula ' + t + ' não existe no cadastro de viaturas.\n\nQueres criá-la agora?')) {
            v = novaViatura(t, eB && eB.value); if (!v) return bad(eT, 'Viatura não criada.');
          } else return bad(eT, 'Escolhe uma matrícula do cadastro.');
        }
        if (v) {
          if (!ativo(v) && !(rec && rec.truck === v.matricula)) return bad(eT, 'Viatura INATIVA (avariada/parada): ' + v.matricula + '.');
          eT.value = v.matricula;
          if (eB && v.marca) { ensureOption(eB, N(v.marca)); eB.value = N(v.marca); }   // a marca vem da matrícula
        }
      }
    }
    return true;
  }
  function sugerirViatura() { var d = $('inDriver'); if (d) applyDriverTruck(d); }
  function onTruckChange(e) {
    var t = e.target, v = viaByPlate(t.value);
    if (t.value) t.value = normPlate(t.value);
    if (v) { t.value = v.matricula; var eB = $(t.id === 'm-truck' ? 'm-brand' : 'inBrand'); if (eB && v.marca) { ensureOption(eB, N(v.marca)); eB.value = N(v.marca); } }
  }

  /* ---------- renomear nos registos antigos ---------- */
  function renameInRecords(field, oldV, newV) {
    var n = 0;
    [['HM_LOGISTICA_DB', true], ['HM_OFICINA_DB', false]].forEach(function (k) {
      var arr = rd(k[0]), ch = false;
      arr.forEach(function (r) { if (r && r[field] === oldV) { r[field + 'Orig'] = r[field + 'Orig'] || oldV; r[field] = newV; ch = true; n++; } });
      if (ch) { wr(k[0], arr); if (k[1]) { try { db = arr; } catch (e) { } } }
    });
    try { if (typeof updateUI === 'function') updateUI(); } catch (e) { }
    return n;
  }
  function countRecs(field, val) { var n = 0; getDb().forEach(function (r) { if (r[field] === val) n++; }); return n; }

  /* ---------- painel no separador Dados ---------- */
  function buildPanel() {
    var tab = $('tab-dados'); if (!tab || $('cadPanel')) return;
    var p = document.createElement('div'); p.className = 'panel'; p.id = 'cadPanel';
    p.innerHTML =
      '<div class="panel-header"><span class="panel-title">Cadastro de Motoristas &amp; Viaturas</span><span class="panel-badge" id="cadBadge">—</span></div>' +
      '<p style="font-size:13px;color:var(--muted2);margin-bottom:14px;line-height:1.6">Fonte única dos nomes e matrículas. Os lançamentos só aceitam motoristas ATIVOS e viaturas ATIVAS deste cadastro; a marca vem da matrícula.</p>' +
      '<div class="btn-group" style="margin-bottom:14px;align-items:center">' +
      '<button class="btn btn-primary" id="cadBtnM" data-act="view-m">Motoristas</button>' +
      '<button class="btn btn-outline" id="cadBtnV" data-act="view-v">Viaturas</button>' +
      '<input type="text" id="cadSearch" placeholder="Pesquisar…" style="flex:1;min-width:140px;background:var(--surface2);border:1px solid var(--border);border-radius:8px;padding:9px 12px;color:var(--text);font-size:13px"></div>' +
      '<div id="cadBodyM"></div><div id="cadBodyV" style="display:none"></div>' +
      '<div class="sep"></div>' +
      '<div style="margin-top:16px"><div style="font-size:11px;color:var(--muted);text-transform:uppercase;letter-spacing:1px;margin-bottom:8px">Migração dos nomes e matrículas antigos (uma vez)</div>' +
      '<p style="font-size:12px;color:var(--muted2);line-height:1.6;margin-bottom:10px">Escolhe o ficheiro <strong style="color:var(--text)">mapeamento_aprovado.json</strong>. Primeiro mostra o que vai mudar; só altera depois de confirmares e faz um backup antes. Os valores originais ficam guardados em cada registo.</p>' +
      '<input type="file" id="migFile" accept=".json,application/json" style="font-size:12px;color:var(--muted2)"> ' +
      '<label style="font-size:12px;color:var(--muted2);margin-left:8px"><input type="checkbox" id="migBrand" checked> acertar também a marca pela matrícula</label>' +
      '<div id="migPreview" style="font-size:12px;color:var(--muted2);line-height:1.7;margin-top:10px"></div>' +
      '<button class="btn btn-primary" id="migApply" style="display:none;margin-top:10px" data-act="mig-apply">✓ Aplicar migração</button></div>';
    tab.insertBefore(p, tab.firstChild);
    p.addEventListener('click', onPanelClick);
    p.addEventListener('change', onPanelChange);
    $('cadSearch').addEventListener('input', renderPanel);
    $('migFile').addEventListener('change', onMigFile);
  }
  var TH = 'style="text-align:left;font-size:11px;color:var(--muted);padding:6px 8px;text-transform:uppercase;letter-spacing:.5px"';
  var BTN = 'class="btn btn-outline" style="padding:4px 9px;font-size:11px"';
  function renderPanel() {
    var panel = $('cadPanel'); if (!panel) return;
    load();
    var q = N($('cadSearch').value);
    $('cadBtnM').className = 'btn ' + (view === 'm' ? 'btn-primary' : 'btn-outline');
    $('cadBtnV').className = 'btn ' + (view === 'v' ? 'btn-primary' : 'btn-outline');
    $('cadBodyM').style.display = view === 'm' ? '' : 'none';
    $('cadBodyV').style.display = view === 'v' ? '' : 'none';
    $('cadBadge').textContent = mot.filter(ativo).length + ' motoristas ativos · ' + via.filter(ativo).length + ' viaturas ativas';
    var recsD = {}, recsT = {};
    getDb().forEach(function (r) { if (r.driver) recsD[r.driver] = (recsD[r.driver] || 0) + 1; if (r.truck) recsT[r.truck] = (recsT[r.truck] || 0) + 1; });
    /* motoristas */
    var rows = mot.slice().sort(function (a, b) { return (ativo(b) - ativo(a)) || byNome(a, b); }).filter(function (m) { return !q || N(m.nome).indexOf(q) >= 0 || N(m.telefone).indexOf(q) >= 0; });
    var h = '<div style="display:flex;gap:8px;flex-wrap:wrap;margin-bottom:12px"><input id="addMNome" placeholder="Nome completo" style="flex:2;min-width:180px;' + inputCss() + '"><input id="addMTel" placeholder="Telefone" style="flex:1;min-width:110px;' + inputCss() + '"><button class="btn btn-primary" data-act="add-m">＋ Novo motorista</button></div>';
    h += '<div class="table-wrap"><table><thead><tr><th ' + TH + '>Nome completo</th><th ' + TH + '>Telefone</th><th ' + TH + '>Viatura</th><th ' + TH + '>Registos</th><th ' + TH + '>Estado</th><th></th></tr></thead><tbody>';
    rows.forEach(function (m) {
      var v = viaOf(m), inc = m.incompleto ? ' <span title="Falta o nome completo — usa Editar" style="color:#f59e0b">⚠ nome por completar</span>' : '';
      h += '<tr style="' + (ativo(m) ? '' : 'opacity:.55') + '"><td>' + esc(m.nome) + inc + (m.nota ? '<div style="font-size:11px;color:var(--muted)">' + esc(m.nota) + '</div>' : '') + '</td><td>' + esc(m.telefone) + '</td><td style="font-family:\'DM Mono\',monospace;font-size:12px">' + esc(v ? v.matricula : '—') + '</td><td>' + (recsD[N(m.nome)] || 0) + '</td><td>' + (ativo(m) ? 'Ativo' : 'Inativo') + '</td>' +
        '<td style="white-space:nowrap"><button ' + BTN + ' data-act="edit-m" data-id="' + m.id + '">✎ Editar</button> <button ' + BTN + ' data-act="tog-m" data-id="' + m.id + '">' + (ativo(m) ? 'Inativar' : 'Ativar') + '</button></td></tr>';
    });
    $('cadBodyM').innerHTML = h + '</tbody></table></div>';
    /* viaturas */
    var vr = via.slice().sort(function (a, b) { return (ativo(b) - ativo(a)) || a.matricula.localeCompare(b.matricula); }).filter(function (v) { return !q || v.matricula.indexOf(q) >= 0 || N(v.marca).indexOf(q) >= 0 || N((motById(v.motoristaId) || {}).nome).indexOf(q) >= 0; });
    var opts = '<option value="">— sem motorista —</option>' + mot.filter(ativo).sort(byNome).map(function (m) { return '<option value="' + m.id + '">' + esc(m.nome) + '</option>'; }).join('');
    h = '<div style="display:flex;gap:8px;flex-wrap:wrap;margin-bottom:12px"><input id="addVMat" placeholder="Matrícula" style="flex:1;min-width:130px;text-transform:uppercase;' + inputCss() + '"><input id="addVMarca" placeholder="Marca" style="flex:1;min-width:110px;text-transform:uppercase;' + inputCss() + '"><input id="addVNi" placeholder="N.I" style="width:80px;' + inputCss() + '"><input id="addVCat" placeholder="Categoria" style="flex:1;min-width:120px;' + inputCss() + '"><button class="btn btn-primary" data-act="add-v">＋ Nova viatura</button></div>';
    h += '<div class="table-wrap"><table><thead><tr><th ' + TH + '>Matrícula</th><th ' + TH + '>Marca</th><th ' + TH + '>N.I</th><th ' + TH + '>Categoria</th><th ' + TH + '>Motorista</th><th ' + TH + '>Registos</th><th ' + TH + '>Estado</th><th></th></tr></thead><tbody>';
    vr.forEach(function (v) {
      h += '<tr style="' + (ativo(v) ? '' : 'opacity:.55') + '"><td style="font-family:\'DM Mono\',monospace;font-size:12px">' + esc(v.matricula) + '</td><td>' + esc(v.marca) + '</td><td>' + esc(v.ni || '—') + '</td><td>' + esc(v.categoria) + (v.nota ? '<div style="font-size:11px;color:var(--muted)">' + esc(v.nota) + '</div>' : '') + '</td>' +
        '<td><select data-vmot="' + v.id + '" style="max-width:210px;' + inputCss() + '">' + opts.replace('value="' + v.motoristaId + '"', 'value="' + v.motoristaId + '" selected') + '</select></td><td>' + (recsT[v.matricula] || 0) + '</td><td>' + (ativo(v) ? 'Ativa' : 'Inativa') + '</td>' +
        '<td style="white-space:nowrap"><button ' + BTN + ' data-act="edit-v" data-id="' + v.id + '">✎ Editar</button> <button ' + BTN + ' data-act="tog-v" data-id="' + v.id + '">' + (ativo(v) ? 'Inativar' : 'Ativar') + '</button></td></tr>';
    });
    $('cadBodyV').innerHTML = h + '</tbody></table></div>';
  }
  function inputCss() { return 'background:var(--surface2);border:1px solid var(--border);border-radius:8px;padding:8px 10px;color:var(--text);font-size:13px'; }

  function onPanelChange(e) {
    var id = e.target.getAttribute && e.target.getAttribute('data-vmot'); if (!id) return;
    var v = null; via.forEach(function (x) { if (x.id === id) v = x; }); if (!v) return;
    v.motoristaId = e.target.value; save(); renderPanel(); fillTrucks(); toast('Motorista da viatura ' + v.matricula + ' atualizado.');
  }
  function onPanelClick(e) {
    var b = e.target.closest ? e.target.closest('[data-act]') : null; if (!b) return;
    var act = b.getAttribute('data-act'), id = b.getAttribute('data-id');
    load();
    if (act === 'view-m') { view = 'm'; return renderPanel(); }
    if (act === 'view-v') { view = 'v'; return renderPanel(); }
    if (act === 'mig-apply') return migApply();
    if (act === 'add-m') {
      var nome = clean($('addMNome').value);
      if (nome.split(' ').length < 2) return toast('Escreve o nome completo (nome e apelido).', 'error');
      if (motByName(nome)) return toast('Já existe um motorista com esse nome.', 'error');
      var sgm = escolherSimilarMot(nome); if (sgm) { renderPanel(); return toast('Já existe: ' + sgm.nome + '. Não foi criado outro.'); }
      if (!confirm('Criar o motorista:\n\n' + nome + '\n\nO nome está certo?')) return;
      mot.push({ id: uid(), nome: nome, telefone: clean($('addMTel').value), estado: 'ATIVO' }); save(); refresh(); return toast('Motorista criado.');
    }
    if (act === 'add-v') {
      var p = normPlate($('addVMat').value), marca = N(clean($('addVMarca').value));
      if (!PLATE_RE.test(p)) return toast('Matrícula inválida (LD-00-00-AA ou LDA-00-00-AA).', 'error');
      if (viaByPlate(p)) return toast('Essa matrícula já existe.', 'error');
      if (!marca) return toast('Indica a marca.', 'error');
      var parv = similarVia(p);
      if (parv.length && !confirm('Já existe uma matrícula parecida:\n\n' + parv.map(descVia).join('\n') + '\n\nTens a certeza de que ' + p + ' é outra viatura?\n\nOK = sim, criar mesmo assim\nCancelar = não criar')) return;
      if (!confirm('Criar a viatura:\n\n' + p + ' · ' + marca + '\n\nEstá certo?')) return;
      via.push({ id: uid(), matricula: p, marca: marca, ni: clean($('addVNi').value), categoria: clean($('addVCat').value), motoristaId: '', estado: 'ATIVO' }); save(); refresh(); return toast('Viatura criada.');
    }
    if (act === 'tog-m') { var m = motById(id); if (!m) return; m.estado = ativo(m) ? 'INATIVO' : 'ATIVO'; save(); return refresh(); }
    if (act === 'tog-v') { var vv = null; via.forEach(function (x) { if (x.id === id) vv = x; }); if (!vv) return; vv.estado = ativo(vv) ? 'INATIVO' : 'ATIVO'; save(); return refresh(); }
    if (act === 'edit-m') {
      var mm = motById(id); if (!mm) return;
      var nn = prompt('Nome completo:', mm.nome); if (nn == null) return; nn = clean(nn);
      if (nn.split(' ').length < 2) return toast('Escreve o nome completo.', 'error');
      var other = motByName(nn); if (other && other.id !== mm.id) return toast('Já existe outro motorista com esse nome.', 'error');
      var tel = prompt('Telefone:', mm.telefone || ''); if (tel == null) return;
      var oldN = N(mm.nome), newN = N(nn);
      if (oldN !== newN) {
        var c = countRecs('driver', oldN);
        mm.nome = nn; mm.incompleto = false;
        mm.telefone = clean(tel); save();
        if (c && confirm('Atualizar também os ' + c + ' registos antigos de "' + oldN + '" para "' + newN + '"?\n(O nome original fica guardado em cada registo.)')) toast(renameInRecords('driver', oldN, newN) + ' registos atualizados.');
      } else { mm.telefone = clean(tel); save(); }
      return refresh();
    }
    if (act === 'edit-v') {
      var v2 = null; via.forEach(function (x) { if (x.id === id) v2 = x; }); if (!v2) return;
      var np = prompt('Matrícula:', v2.matricula); if (np == null) return; np = normPlate(np);
      if (!PLATE_RE.test(np)) return toast('Matrícula inválida.', 'error');
      var ov = viaByPlate(np); if (ov && ov.id !== v2.id) return toast('Já existe outra viatura com essa matrícula.', 'error');
      var nm = prompt('Marca:', v2.marca || ''); if (nm == null) return;
      var ni = prompt('N.I:', v2.ni || ''); if (ni == null) return;
      var cat = prompt('Categoria:', v2.categoria || ''); if (cat == null) return;
      var oldP = v2.matricula; v2.matricula = np; v2.marca = N(clean(nm)); v2.ni = clean(ni); v2.categoria = clean(cat); save();
      if (oldP !== np) { var c2 = countRecs('truck', oldP); if (c2 && confirm('Atualizar também os ' + c2 + ' registos antigos de ' + oldP + ' para ' + np + '?\n(A matrícula original fica guardada em cada registo.)')) toast(renameInRecords('truck', oldP, np) + ' registos atualizados.'); }
      return refresh();
    }
  }

  /* ---------- migração dos nomes/matrículas antigos ---------- */
  var migMap = null;
  function resolveDriver(r, map) {
    var rg = map.regras_por_registo || [];
    for (var i = 0; i < rg.length; i++) if (r.driver === N(rg[i].motorista) && r.truck === N(rg[i].matricula)) return N(rg[i].nome);
    var e = (map.motoristas || {})[r.driver];
    return e ? N(e.nome) : null;
  }
  function migPlan(map, useBrand) {
    var plan = { d: 0, t: 0, b: 0, tot: 0, semMot: {}, falta: {} };
    var sets = [rd('HM_LOGISTICA_DB'), rd('HM_OFICINA_DB')];
    sets.forEach(function (arr) {
      arr.forEach(function (r) {
        plan.tot++;
        if (r.nomesV1) return;                 // já migrado
        var nd = r.driver ? resolveDriver(r, map) : null;
        if (nd && nd !== r.driver) { plan.d++; if (!motByName(nd)) plan.falta[nd] = 1; }
        else if (r.driver && !nd && !motByName(r.driver)) plan.semMot[r.driver] = (plan.semMot[r.driver] || 0) + 1;
        var nt = r.truck ? ((map.matriculas || {})[r.truck] || r.truck) : r.truck;
        if (nt !== r.truck) plan.t++;
        if (useBrand) { var v = viaByPlate(nt); if (v && v.marca && N(v.marca) !== (r.brand || '')) plan.b++; }
      });
    });
    return plan;
  }
  function onMigFile(e) {
    var f = e.target.files && e.target.files[0]; if (!f) return;
    var rdr = new FileReader();
    rdr.onload = function () {
      try { migMap = JSON.parse(rdr.result); } catch (er) { migMap = null; $('migPreview').textContent = 'Ficheiro inválido.'; return; }
      load();
      if (!mot.length || !via.length) { $('migPreview').innerHTML = '<span style="color:#f87171">O cadastro ainda não está neste dispositivo. Sincroniza (liga a rede, espera "Sincronizado") e tenta de novo.</span>'; return; }
      var p = migPlan(migMap, $('migBrand').checked);
      var falta = Object.keys(p.falta);
      var top = Object.keys(p.semMot).sort(function (a, b) { return p.semMot[b] - p.semMot[a]; }).slice(0, 8).map(function (k) { return esc(k) + ' (' + p.semMot[k] + ')'; }).join(', ');
      $('migPreview').innerHTML = '<strong style="color:var(--text)">Pré-visualização (nada foi alterado):</strong><br>' +
        'Registos com motorista a atualizar: <strong style="color:var(--accent)">' + p.d + '</strong><br>' +
        'Registos com matrícula a corrigir: <strong style="color:var(--accent)">' + p.t + '</strong><br>' +
        ($('migBrand').checked ? 'Registos com marca a acertar: <strong style="color:var(--accent)">' + p.b + '</strong><br>' : '') +
        (falta.length ? '<span style="color:#f87171">Atenção: ' + falta.length + ' nome(s) do mapa não existem no cadastro: ' + esc(falta.slice(0, 5).join(', ')) + '. Corre primeiro o SQL do cadastro.</span><br>' : '') +
        'Sem correspondência (ficam como estão): ' + (top || 'nenhum');
      $('migApply').style.display = falta.length ? 'none' : '';
    };
    rdr.readAsText(f);
  }
  function migApply() {
    if (!migMap) return;
    var useBrand = $('migBrand').checked, p = migPlan(migMap, useBrand);
    if (!confirm('Vão ser alterados ' + p.d + ' motoristas, ' + p.t + ' matrículas' + (useBrand ? ' e ' + p.b + ' marcas' : '') + '.\n\nPrimeiro é descarregado um backup. Continuar?')) return;
    try { if (typeof backupData === 'function') backupData(); } catch (e) { }
    var done = { d: 0, t: 0, b: 0 };
    [['HM_LOGISTICA_DB', true], ['HM_OFICINA_DB', false]].forEach(function (k) {
      var arr = rd(k[0]);
      arr.forEach(function (r) {
        if (r.nomesV1) return;                 // já migrado: não mexe duas vezes
        r.nomesV1 = 1;
        if (r.driver) { var nd = resolveDriver(r, migMap); if (nd && nd !== r.driver) { r.driverOrig = r.driverOrig || r.driver; r.driver = nd; done.d++; } }
        if (r.truck) { var nt = (migMap.matriculas || {})[r.truck]; if (nt && nt !== r.truck) { r.truckOrig = r.truckOrig || r.truck; r.truck = nt; done.t++; } }
        if (useBrand && r.truck) { var v = viaByPlate(r.truck); if (v && v.marca && N(v.marca) !== (r.brand || '')) { if (r.brand) r.brandOrig = r.brandOrig || r.brand; r.brand = N(v.marca); done.b++; } }
      });
      wr(k[0], arr);
      if (k[1]) { try { db = arr; } catch (e) { } }
    });
    try { if (typeof updateUI === 'function') updateUI(); } catch (e) { }
    $('migApply').style.display = 'none';
    $('migPreview').innerHTML = '<span style="color:#4ade80">Migração feita: ' + done.d + ' motoristas, ' + done.t + ' matrículas' + (useBrand ? ', ' + done.b + ' marcas' : '') + '. O servidor é atualizado automaticamente (podem demorar uns minutos).</span>';
    migMap = null; refresh();
    toast('Migração concluída.');
  }

  /* ---------- validação ao vivo · motorista→viatura · aviso de duplicado ---------- */
  var PAIRS = { 'inDriver': { t: 'inTruck', b: 'inBrand', date: 'inDate', dep: 'inDep' }, 'm-driver': { t: 'm-truck', b: 'm-brand', date: 'm-date', dep: 'm-dep' } };
  var TRUCK_OF = { 'inTruck': 'inDriver', 'm-truck': 'm-driver' };
  var DUPKEY = { 'inDate': 'inDriver', 'inDep': 'inDriver', 'm-date': 'm-driver', 'm-dep': 'm-driver' };
  var tmr = {};
  function curRec(driverId) { if (driverId !== 'm-driver') return null; try { return db[modalIdx] || null; } catch (e) { return null; } }
  function hint(el, html, color) {
    if (!el || !el.parentNode) return;
    var h = el.parentNode.querySelector('.cadHint[data-for="' + el.id + '"]');
    if (!html) { if (h) h.parentNode.removeChild(h); return; }
    if (!h) { h = document.createElement('div'); h.className = 'cadHint'; h.setAttribute('data-for', el.id); h.style.cssText = 'font-size:11px;margin-top:4px;line-height:1.4'; el.parentNode.appendChild(h); }
    h.style.color = color; h.innerHTML = html;
  }
  function clearHints(scope) { var l = document.querySelectorAll((scope || 'body') + ' .cadHint'); for (var i = 0; i < l.length; i++) l[i].parentNode.removeChild(l[i]); }
  var GREEN = '#4ade80', AMBER = '#f59e0b', RED = '#f87171';
  function fixLink(inputId, val) { return '<a href="#" data-cad-fix="' + inputId + '" data-val="' + esc(val) + '" style="color:inherit;text-decoration:underline;font-weight:600">' + esc(val) + '</a>'; }

  function checkDriver(el, final) {
    var rec = curRec(el.id), d = N(el.value);
    if (!d || !mot.length) return hint(el, '');
    var m = motByName(d);
    if (m) {
      if (!ativo(m) && !(rec && N(rec.driver) === d)) return hint(el, '✗ Motorista INATIVO — ativa-o em Dados › Cadastro', RED);
      return hint(el, '✓ Motorista no cadastro', GREEN);
    }
    if (rec && N(rec.driver) === d) return hint(el, '');
    var sd = strip(d);
    if (!final && mot.some(function (x) { return ativo(x) && strip(x.nome).indexOf(sd) >= 0; })) return hint(el, '');   // ainda a escrever
    var sg = similarMot(d);
    if (sg.length) return hint(el, '⚠ Não existe. Querias dizer ' + fixLink(el.id, N(sg[0].nome)) + (ativo(sg[0]) ? '' : ' (INATIVO)') + '?', AMBER);
    hint(el, '⚠ Não existe no cadastro — ao gravar será pedido para o criar', AMBER);
  }
  function checkTruck(el, final) {
    var rec = curRec(TRUCK_OF[el.id]), raw = String(el.value || '').trim();
    if (!raw || !via.length) return hint(el, '');
    var p = normPlate(raw), v = viaByPlate(p);
    if (v) {
      if (!ativo(v) && !(rec && rec.truck === v.matricula)) return hint(el, '✗ Viatura INATIVA (avariada/parada)', RED);
      var m = motById(v.motoristaId);
      return hint(el, '✓ ' + esc(v.marca || '') + (m ? ' · ' + esc(m.nome) : ''), GREEN);
    }
    if (rec && rec.truck === p) return hint(el, '');
    if (!PLATE_RE.test(p)) return final ? hint(el, '⚠ Formato inválido (LD-00-00-AA ou LDA-00-00-AA)', AMBER) : hint(el, '');
    var sg = similarVia(p);
    if (sg.length) return hint(el, '⚠ Não existe. Querias dizer ' + fixLink(el.id, sg[0].matricula) + (ativo(sg[0]) ? '' : ' (INATIVA)') + '?', AMBER);
    hint(el, '⚠ Matrícula não existe no cadastro — ao gravar será pedido para a criar', AMBER);
  }
  function fmtD(d) { var a = String(d || '').split('-'); return a.length === 3 ? a[2] + '/' + a[1] + '/' + a[0] : d; }
  function findDup(d, date, dep, rec) {
    if (!d || !date || !dep) return null;
    var a = getDb();
    for (var i = 0; i < a.length; i++) {
      var r = a[i];
      if (r === rec || (rec && rec.id && r.id === rec.id)) continue;
      if (N(r.driver) === d && r.date === date && r.dep === dep) return r;
    }
    return null;
  }
  function dupText(r) { return N(r.driver) + ' já tem um lançamento em ' + fmtD(r.date) + ' às ' + r.dep + ' (' + (r.truck || 'sem viatura') + (r.route ? ' · ' + r.route : '') + ')'; }
  function checkDup(driverId) {
    var P = PAIRS[driverId], eD = $(driverId), eDep = P && $(P.dep), eDate = P && $(P.date);
    if (!eD || !eDep || !eDate) return;
    var r = findDup(N(eD.value), eDate.value, eDep.value, curRec(driverId));
    hint(eDep, r ? '⚠ Possível duplicado: ' + esc(dupText(r)) : '', AMBER);
  }
  function confirmarDup(idD, rec) {
    var P = PAIRS[idD], eD = $(idD); if (!P || !eD) return true;
    var eDate = $(P.date), eDep = $(P.dep); if (!eDate || !eDep) return true;
    var r = findDup(N(eD.value), eDate.value, eDep.value, rec || null);
    if (!r) return true;
    if (confirm('Possível lançamento duplicado:\n\n' + dupText(r) + '\n\nGravar mesmo assim?')) return true;
    eDep.focus(); return false;
  }
  function validarForm(idD, idT, idB, rec) { return validarCad(idD, idT, idB, rec) && confirmarDup(idD, rec); }

  /* o motorista manda na viatura: ao mudar de motorista, troca a viatura (e a marca) que o sistema tinha posto;
     uma matrícula escrita à mão pelo utilizador nunca é apagada */
  function applyDriverTruck(dEl) {
    var P = PAIRS[dEl.id]; if (!P) return;
    var eT = $(P.t), eB = $(P.b); if (!eT) return;
    load();
    var auto = eT.getAttribute('data-cad-auto') || '';
    if (eT.value && eT.value !== auto) return;                       // matrícula manual: não mexe
    var m = motByName(dEl.value), v = m ? viaOf(m) : null;
    if (v) {
      if (eT.value !== v.matricula) {
        eT.value = v.matricula; eT.setAttribute('data-cad-auto', v.matricula);
        if (eB && v.marca) { ensureOption(eB, N(v.marca)); eB.value = N(v.marca); }
      }
    } else if (auto && eT.value === auto && (m || !N(dEl.value))) {  // novo motorista sem viatura (ou campo vazio): limpa a do anterior
      var old = viaByPlate(auto);
      eT.value = ''; eT.removeAttribute('data-cad-auto');
      if (eB && old && N(old.marca) === eB.value) eB.value = '';
    }
    checkTruck(eT, false);
  }

  function liveEval(el, final) {
    load();
    if (PAIRS[el.id]) { checkDriver(el, final); applyDriverTruck(el); checkDup(el.id); }
    else if (TRUCK_OF[el.id]) checkTruck(el, final);
    else if (DUPKEY[el.id]) checkDup(DUPKEY[el.id]);
  }
  function watched(id) { return id && (PAIRS[id] || TRUCK_OF[id] || DUPKEY[id]); }
  function initLive() {
    document.addEventListener('input', function (e) {
      var el = e.target; if (!watched(el.id)) return;
      clearTimeout(tmr[el.id]); tmr[el.id] = setTimeout(function () { liveEval(el, false); }, 150);
    });
    document.addEventListener('focusout', function (e) { var el = e.target; if (!watched(el.id)) return; clearTimeout(tmr[el.id]); liveEval(el, true); });
    document.addEventListener('change', function (e) { var el = e.target; if (watched(el.id)) liveEval(el, true); });
    document.addEventListener('mousedown', function (e) {           // "Querias dizer X?" — um toque corrige
      var a = e.target.closest ? e.target.closest('[data-cad-fix]') : null; if (!a) return;
      e.preventDefault();
      var el = $(a.getAttribute('data-cad-fix')); if (!el) return;
      el.value = a.getAttribute('data-val'); liveEval(el, true);
    });
    document.addEventListener('click', function (e) { if (e.target.closest && e.target.closest('[data-cad-fix]')) e.preventDefault(); });
    document.addEventListener('reset', function (e) {
      if (e.target.id !== 'mainForm') return;
      setTimeout(function () { clearHints('#mainForm'); var t = $('inTruck'); if (t) t.removeAttribute('data-cad-auto'); }, 0);
    });
    if (typeof window.openModal === 'function') {
      var om = window.openModal;
      window.openModal = function () { var r = om.apply(this, arguments); clearHints('#editModal'); var t = $('m-truck'); if (t) t.removeAttribute('data-cad-auto'); checkDup('m-driver'); return r; };
    }
  }

  /* ---------- arranque ---------- */
  function init() {
    buildPanel(); refresh(); initLive();
    var t = $('inTruck'); if (t) t.addEventListener('change', onTruckChange);
    var mt = $('m-truck'); if (mt) mt.addEventListener('change', onTruckChange);
    /* ao escolher um motorista, sugere a viatura dele */
    if (typeof window.selectDriver === 'function') {
      var sd = window.selectDriver;
      window.selectDriver = function (v) { sd(v); var d = $('inDriver'); if (d) liveEval(d, true); };
    }
    /* o separador Dados desenha o painel quando abre */
    if (typeof window.switchTab === 'function') {
      var st = window.switchTab;
      window.switchTab = function (id) { var r = st.apply(this, arguments); if (id === 'tab-dados') renderPanel(); return r; };
    }
  }
  window.HMCad = { refresh: refresh, validarForm: validarForm, renderPanel: renderPanel, normPlate: normPlate, _t: { resolveDriver: resolveDriver, normPlate: normPlate, nameSim: nameSim, similarMot: similarMot, similarVia: similarVia } };
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init); else init();
})();
