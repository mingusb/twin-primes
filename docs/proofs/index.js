(() => {
  'use strict';
  const el = id => document.getElementById(id);
  const ui = Object.fromEntries(['query','total','reset','list','reader','empty','title','name','statement',
    'locator','share','links','extra','axioms'].map(id => [id,el(id)]));
  if (!window.proofIndex) {
    ui.total.textContent = 'Index unavailable. Reload or open the PDF.';
    ui.query.disabled = true;
    return;
  }
  const {groups,records} = window.proofIndex;
  const byName = new Map(records.map(r => [r.name,r]));
  const initial = 'Calculator.Measured.recovered';
  const number = value => value.toLocaleString('en-US');
  const mobile = matchMedia('(max-width:710px)');
  const norm = value => value.normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase()
    .replace(/(?<=\d),(?=\d)/g,'').replace(/[_.:/-]+/g,' ').replace(/\s+/g,' ').trim();
  const index = records.map(r => norm([r.name,r.path,r.statement,
      ...r.groups.flatMap(id => groups[id].slice(0,2))].join(' ')));
  const link = (label,href) => {
    const a = document.createElement('a');
    a.textContent = label;
    a.href = href;
    return a;
  };
  let selected, active, hits = [], links = new Map(), timeout;
  function setHash(name) {
    const hash = name ? '#' + encodeURIComponent(name) : location.pathname + location.search;
    if (location.protocol === 'file:') {
      const target = new URL(location.href);
      target.hash = name || '';
      history.replaceState(null,'',target.href);
    } else history.replaceState(null,'',hash);
  }
  function statement(text) {
    const parts = text.split(/(\b[0-9]+\b|[∀∃≤≥∧∨¬∈↔→=⊆≠∑∏])/gu);
    const fragment = document.createDocumentFragment();
    parts.forEach((part,i) => {
      if (i%2 === 0) fragment.append(part);
      else {
        const span = document.createElement(/^\d/.test(part) ? 'i' : 'em');
        span.textContent = part;
        fragment.append(span);
      }
    });
    ui.statement.replaceChildren(fragment);
  }
  function select(record, reveal=false) {
    if (active) active.removeAttribute('aria-current');
    selected = record;
    active = links.get(record?.name);
    ui.reader.hidden = !record;
    ui.empty.hidden = !!record;
    if (!record) return;
    if (active) {
      active.setAttribute('aria-current','true');
      if (reveal) {
        const destination = active;
        function center() {
          if (active !== destination) return;
          const middle = active.getBoundingClientRect().top - ui.list.getBoundingClientRect().top -
            (ui.list.clientHeight-active.offsetHeight)/2;
          ui.list.scrollTop = Math.max(0, ui.list.scrollTop + middle);
        }
        center();
        requestAnimationFrame(center);
      }
    }
    const [,title,page] = groups[record.groups[0]];
    document.title = record.name + ' · Twin-prime proofs';
    ui.locator.textContent = 'Paper entry ' + (record.groups[0]+1) + ' of ' + groups.length;
    ui.title.textContent = title;
    ui.name.textContent = record.name;
    statement(record.statement);
    ui.links.replaceChildren(
      link('Source · line '+number(record.line)+' ↗','https://github.com/mingusb/twin-primes/blob/main/Lean/'+record.path+'#L'+record.line),
      link('Paper · p. '+page, 'PrimeWindows-Research.pdf#page='+page),
      link('Appendix · p. '+number(record.page), 'PrimeWindows-Appendix.pdf#page='+record.page));
    ui.extra.replaceChildren(...record.groups.slice(1).map(id => {
      const [,other,pg]=groups[id];
      return link('Also on p. '+pg+' · '+other,'PrimeWindows-Research.pdf#page='+pg);
    }));
    ui.axioms.textContent = record.axioms.join(' · ') || 'None';
    clearTimeout(timeout);
    ui.share.textContent = 'Copy link';
  }
  function results(preferred) {
    const tokens = norm(ui.query.value).split(' ').filter(Boolean);
    hits = tokens.length ? records.filter((_,i) => tokens.every(t => index[i].includes(t))) : records;
    links = new Map();
    const fragment = document.createDocumentFragment();
    for (const r of hits) {
      const a = link('','#'+encodeURIComponent(r.name));
      const b = document.createElement('b');
      b.textContent = r.name;
      const small = document.createElement('small');
      small.textContent = groups[r.groups[0]][1];
      a.append(b,small);
      links.set(r.name,a);
      fragment.append(a);
    }
    ui.list.replaceChildren(fragment);
    ui.list.scrollTop = 0;
    ui.total.textContent = tokens.length ? number(hits.length)+' of '+number(records.length)+' theorems' : 'All '+number(records.length)+' theorems';
    ui.reset.hidden = !ui.query.value;
    select(preferred && links.has(preferred.name) ? preferred : hits[0],!!preferred);
  }
  function follow(revealOnMobile) {
    let name;
    try { name = decodeURIComponent(location.hash.slice(1)); } catch { name = ''; }
    const target = byName.get(name || initial);
    if (!target) {
      ui.query.value = name;
      results();
      return;
    }
    if (!links.has(target.name)) {
      ui.query.value='';
      results(target);
    } else select(target,true);
    if (revealOnMobile && mobile.matches) ui.reader.scrollIntoView({block:'start'});
  }
  ui.query.addEventListener('input',() => {
    results();
    setHash(selected?.name);
  });
  ui.query.addEventListener('keydown',e => {
    if (!active || !['ArrowDown','Enter'].includes(e.key)) return;
    e.preventDefault();
    if (e.key === 'ArrowDown') active.focus();
    else ui.reader.focus();
  });
  ui.reset.addEventListener('click',() => {
    ui.query.value='';
    results(selected || byName.get(initial));
    setHash(selected?.name);
    ui.query.focus();
  });
  ui.list.addEventListener('keydown', e => {
    if (!['ArrowDown','ArrowUp','Home','End'].includes(e.key)) return;
    const nearby = e.key === 'Home' ? ui.list.firstElementChild : e.key === 'End' ? ui.list.lastElementChild :
      e.key === 'ArrowDown' ? e.target.nextElementSibling : e.target.previousElementSibling;
    e.preventDefault();
    if (e.target===ui.list) active?.focus();
    else if (nearby) nearby.focus();
  });
  document.addEventListener('keydown', e => {
    if (e.key === '/' && e.target!==ui.query && !e.ctrlKey && !e.metaKey && !e.altKey) {
      e.preventDefault();
      ui.query.focus();
      ui.query.select();
    }
  });
  document.addEventListener('click',e => {
    const a = e.target.closest('a[href^="#"]');
    if (!a || e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
    if (location.hash === a.hash) { e.preventDefault(); follow(true); }
  });
  ui.share.addEventListener('click',async () => {
    if (!selected) return;
    const url = 'https://mingusb.github.io/twin-primes/proofs/#'+encodeURIComponent(selected.name);
    try {
      await navigator.clipboard.writeText(url);
      ui.share.textContent='Copied';
      clearTimeout(timeout);
      timeout = setTimeout(() => { ui.share.textContent='Copy link'; },1800);
    } catch { window.prompt('Copy this theorem link',url); }
  });
  addEventListener('hashchange',() => follow(true));
  follow(false);
})();
