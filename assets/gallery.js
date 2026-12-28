// The directory itself is plain HTML. Only filtering needs JavaScript.
const search = document.querySelector('#keywords');
const buttons = [...document.querySelectorAll('.tags button')];
const cards = [...document.querySelectorAll('.card')];
const results = document.querySelector('#count');
const empty = document.querySelector('#empty');
const normalize = text => text.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const words = cards.map(card => normalize([card.textContent,card.dataset.words,card.dataset.topic].join(' ')));
let subject = 'all';
function filter() {
  const terms = normalize(search.value).trim().split(/\s+/);
  let visible = 0;
  cards.forEach((card,index) => {
    const matches = (subject === 'all' || card.dataset.topic === subject) &&
      terms.every(term => words[index].includes(term));
    card.hidden = !matches;
    if (matches) visible++;
  });
  for (const button of buttons) button.setAttribute('aria-pressed', String(subject === button.dataset.topic));
  results.textContent = visible + ' of ' + cards.length + ' experiments';
  empty.hidden = visible !== 0;
}
const reset = () => { subject='all'; search.value=''; filter(); search.focus(); };
buttons.forEach(button => button.addEventListener('click', () => {subject=button.dataset.topic; filter();}));
search.addEventListener('input', filter);
search.addEventListener('keydown', event => { if (event.key === 'Escape') reset(); });
document.querySelector('#clear').addEventListener('click', reset);
window.addEventListener('pageshow', filter);
document.querySelector('#tools').hidden = false;
document.querySelector('.filters').hidden = false;
filter();
