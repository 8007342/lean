// Tlatoāni and Mācron, drawn as small SVG parts and placed in scenes.
//
// They follow the operator's canon (openspec/changes/proof-shows/characters.md): Tlatoāni is a pink
// axolotl with exactly one tail and no moustache; Mācron is a toy-sized cream robot with a dark
// screen, one antenna orb and a replaceable right arm. The pictures hold no text. They are
// illustrations beside the mathematics, never diagrams of it.
const P = { pink: '#F7B4AB', shade: '#EE9C97', gill: '#EC6F7B', deep: '#D9566A', cream: '#EFE0C4', teal: '#276D69', dark: '#123E42', eye: '#23201F', shell: '#E9DABD', edge: '#B9A682', screen: '#102B2E', cyan: '#62D6D1', wood: '#B98353', woodDark: '#8E5F38', leaf: '#7FA06A' };

const EYES = { // Tlatoāni
  calm: '<g class="blink"><circle cx="78" cy="82" r="10.5"/><circle cx="122" cy="82" r="10.5"/></g><g fill="#fff"><circle cx="81.5" cy="78" r="3.4"/><circle cx="125.5" cy="78" r="3.4"/><circle cx="75" cy="86" r="1.5"/><circle cx="119" cy="86" r="1.5"/></g>',
  side: '<g class="blink"><circle cx="78" cy="82" r="10.5"/><circle cx="122" cy="82" r="10.5"/></g><g fill="#fff"><circle cx="84" cy="80" r="3.6"/><circle cx="128" cy="80" r="3.6"/><circle cx="80" cy="87" r="1.5"/><circle cx="124" cy="87" r="1.5"/></g>',
};
const MOUTH = {
  smile: '<path d="M89 99 Q100 110 111 99"/>', smirk: '<path d="M91 102 Q103 108 112 98"/>',
  puzzled: '<path d="M90 106 Q96 98 102 104 T113 102"/>', oh: '<ellipse cx="101" cy="104" rx="5" ry="6" fill="#9C3F4A"/>',
};
const BROW = { puzzled: '<path d="M66 68 Q74 61 84 66 M116 63 Q126 60 133 69"/>', oh: '<path d="M67 65 Q76 59 85 63 M115 63 Q124 59 133 65"/>' };

const gills = `<g class="sway"><g fill="${P.pink}" stroke="${P.gill}" stroke-width="5" stroke-linecap="round" stroke-dasharray=".1 6.4">
<path d="M60 58 C44 48 28 34 22 14 C38 18 58 32 70 48 Z"/><path d="M48 80 C30 76 12 68 2 54 C20 50 42 58 54 68 Z"/><path d="M48 98 C32 104 16 106 3 100 C14 88 34 84 50 88 Z"/></g>
<g fill="none" stroke="${P.deep}" stroke-width="4" stroke-linecap="round"><path d="M58 52 C46 43 36 32 30 22"/><path d="M44 74 C30 70 20 64 12 58"/><path d="M42 94 C30 97 20 98 12 97"/></g></g>`;

/** The head alone, so that it can peek over things. 200 x 135. */
const head = (mood = 'smile', look = 'calm') => `${gills}<g transform="translate(200 0) scale(-1 1)">${gills}</g>
<ellipse cx="100" cy="82" rx="58" ry="46" fill="${P.pink}"/>
<g fill="${P.shade}" opacity=".55"><circle cx="92" cy="46" r="3"/><circle cx="104" cy="43" r="4"/><circle cx="114" cy="50" r="2.6"/><circle cx="80" cy="53" r="2.2"/><circle cx="124" cy="58" r="2"/></g>
<g fill="${P.gill}" opacity=".45"><ellipse cx="61" cy="99" rx="8" ry="5"/><ellipse cx="139" cy="99" rx="8" ry="5"/></g>
<g fill="${P.eye}">${EYES[look]}</g><g fill="none" stroke="${P.eye}" stroke-width="3" stroke-linecap="round">${MOUTH[mood]}${BROW[mood] ?? ''}</g>`;

/** The whole axolotl, with exactly one tail. 210 x 232. `arm` is 'down', 'chin' or 'point'. */
const tlatoani = ({ mood, look, arm = 'down' } = {}) => `<path class="tail" d="M138 188 C178 196 202 170 190 128 C216 160 208 216 140 214 Z" fill="${P.pink}" stroke="${P.shade}" stroke-width="2"/>
<g fill="${P.pink}"><ellipse cx="80" cy="221" rx="17" ry="9"/><ellipse cx="122" cy="221" rx="17" ry="9"/></g>
<path d="M68 118 C58 146 50 182 50 216 L152 216 C152 182 144 146 134 118 Q100 138 68 118 Z" fill="${P.cream}"/>
<path d="M68 118 C62 134 57 152 54 172 L86 172 L101 146 L116 172 L148 172 C146 152 140 134 134 118 L101 146 Z" fill="${P.teal}"/>
<path d="M51 204 H152" stroke="${P.teal}" stroke-width="9"/><path d="M60 204 l6 -4 6 4 -6 4z M84 204 l6 -4 6 4 -6 4z M108 204 l6 -4 6 4 -6 4z M132 204 l6 -4 6 4 -6 4z" fill="${P.cream}"/>
<g fill="${P.cream}" stroke="${P.teal}" stroke-width="3"><path d="M66 130 C48 142 42 160 48 176 L66 172 C64 158 68 148 76 142 Z"/></g><circle cx="57" cy="180" r="9" fill="${P.pink}"/>
${head(mood, look)}
${arm === 'chin' ? `<path d="M136 132 C152 146 150 158 138 160 C126 156 122 146 122 134 Z" fill="${P.cream}" stroke="${P.teal}" stroke-width="3"/><circle cx="122" cy="126" r="10" fill="${P.pink}" stroke="${P.shade}" stroke-width="1.5"/>`
    : arm === 'point' ? `<path d="M134 130 C154 128 166 120 172 110 L182 122 C172 138 152 148 136 148 Z" fill="${P.cream}" stroke="${P.teal}" stroke-width="3"/><circle cx="181" cy="111" r="9" fill="${P.pink}"/><path d="M184 106 L193 95" stroke="${P.pink}" stroke-width="6" stroke-linecap="round"/>`
      : `<path d="M136 130 C154 142 160 160 154 176 L136 172 C138 158 134 148 126 142 Z" fill="${P.cream}" stroke="${P.teal}" stroke-width="3"/><circle cx="145" cy="180" r="9" fill="${P.pink}"/>`}`;

const FACE = {
  happy: '<path d="M33 53 q6 -9 12 0 M55 53 q6 -9 12 0"/>',
  look: '<path d="M39 46 v7 M61 46 v7"/>',
  focus: '<path d="M34 45 l9 5 -9 5 M66 45 l-9 5 9 5"/>',
  oops: '<circle cx="39" cy="50" r="4.5"/><circle cx="61" cy="50" r="4.5"/><path d="M47 59 h6"/>',
};
/** Mācron, 100 x 132. `left` and `right` are arm poses: 'down' or 'up'. */
const macron = ({ face = 'happy', left = 'down', right = 'down', legs = true } = {}) => `<path d="M50 24 V14" stroke="${P.teal}" stroke-width="3"/><circle class="orb" cx="50" cy="9" r="5.5" fill="${P.cyan}"/>
${legs ? `<g fill="${P.shell}" stroke="${P.edge}" stroke-width="1.5"><rect x="33" y="104" width="12" height="17" rx="5"/><rect x="55" y="104" width="12" height="17" rx="5"/></g><g fill="${P.teal}"><rect x="29" y="119" width="18" height="9" rx="4.5"/><rect x="53" y="119" width="18" height="9" rx="4.5"/></g>` : ''}
<g fill="none" stroke-linecap="round"><path d="${left === 'up' ? 'M31 86 Q14 78 14 58' : 'M31 86 Q16 92 16 106'}" stroke="${P.shell}" stroke-width="10"/><path d="${right === 'up' ? 'M69 86 Q86 78 86 58' : 'M69 86 Q84 92 84 106'}" stroke="${P.shell}" stroke-width="10"/><path d="${right === 'up' ? 'M81 73 L88 69' : 'M79 97 L87 100'}" stroke="${P.teal}" stroke-width="4"/></g>
<g fill="${P.teal}"><circle cx="${left === 'up' ? 14 : 16}" cy="${left === 'up' ? 55 : 109}" r="6"/><circle cx="${right === 'up' ? 86 : 84}" cy="${right === 'up' ? 55 : 109}" r="6"/><circle cx="12" cy="49" r="6"/><circle cx="88" cy="49" r="6"/></g>
<rect x="31" y="76" width="38" height="32" rx="11" fill="${P.shell}" stroke="${P.edge}" stroke-width="1.5"/><path d="M38 99 H62" stroke="${P.teal}" stroke-width="4" stroke-linecap="round"/>
<rect x="13" y="24" width="74" height="52" rx="16" fill="${P.shell}" stroke="${P.edge}" stroke-width="1.5"/><rect x="21" y="31" width="58" height="37" rx="10" fill="${P.screen}"/>
<g class="blink" fill="none" stroke="${P.cyan}" stroke-width="4" stroke-linecap="round" stroke-linejoin="round">${FACE[face]}</g>`;

const at = (x, y, s, inner, extra = '') => `<g transform="translate(${x} ${y}) scale(${s})${extra}">${inner}</g>`;
const arrow = (x, y, len, cls = '') => `<path class="${cls}" d="M${x} ${y} V${y - len} M${x - 6} ${y - len + 8} L${x} ${y - len} L${x + 6} ${y - len + 8}" fill="none" stroke="${P.gill}" stroke-width="4.5" stroke-linecap="round" stroke-linejoin="round"/>`;
const plant = (x, y, s) => at(x, y, s, `<g fill="none" stroke="${P.leaf}" stroke-width="5" stroke-linecap="round"><path d="M0 0 Q-6 -24 -26 -30 M0 0 Q-2 -30 -12 -44 M0 0 Q2 -32 8 -48 M0 0 Q6 -26 24 -36 M0 0 Q12 -14 32 -14 M0 0 Q-12 -12 -32 -10"/></g><path d="M-2 -10 Q0 -26 4 -34" stroke="${P.gill}" stroke-width="4" fill="none" stroke-linecap="round"/>`);
const ground = (y) => `<path d="M10 ${y} H410" stroke="currentColor" opacity=".22" stroke-width="2" stroke-linecap="round"/>`;

// Each scene: size, what a screen reader hears, the caption, and the drawing.
const SCENES = {
  hello: {
    h: 236, alt: 'Tlatoāni, a pink axolotl, looks with interest at a wobbly tower of blocks. Mācron, a tiny robot, stands on top and reaches up with one more.',
    cap: 'Tlatoāni built the platform and can’t resist looking in. Mācron is helping. Mostly.',
    art: () => ground(226) + plant(382, 226, 0.9) + at(14, 0, 0.98, tlatoani({ mood: 'smirk', look: 'side', arm: 'chin' }))
      + `<g class="wobble"><g stroke="${P.woodDark}" stroke-width="2"><rect x="268" y="190" width="62" height="36" rx="5" fill="${P.wood}"/><rect x="276" y="156" width="52" height="34" rx="5" fill="${P.cream}"/><rect x="266" y="124" width="54" height="32" rx="5" fill="${P.shade}"/></g>${at(258, 16, 0.84, macron({ face: 'focus', right: 'up' }))}<rect x="318" y="36" width="26" height="22" rx="4" fill="${P.cyan}" stroke="${P.teal}" stroke-width="2"/></g>`,
  },
  arrows: {
    h: 210, alt: 'Three Mācrons each hold up an arrow. A fourth stands on a box above them with empty hands. Tlatoāni points at it.',
    cap: 'Everyone has an arrow pointing up, except the one at the top. Tlatoāni noticed first.',
    art: () => ground(200) + at(4, 12, 0.82, tlatoani({ mood: 'smile', look: 'side', arm: 'point' }))
      + [[184, 0], [240, 1], [359, 2]].map(([x, i]) => at(x, 126, 0.56, macron({ face: i === 1 ? 'look' : 'happy', right: 'up' })) + arrow(x + 48, 156, 40, 'bob')).join('')
      + `<rect x="298" y="112" width="58" height="88" rx="5" fill="${P.wood}" stroke="${P.woodDark}" stroke-width="2"/>` + at(299, 38, 0.56, macron({ face: 'oops' })),
  },
  primes: {
    h: 170, alt: 'Mācron walks along a row of stepping stones with a basket and gasps as two glowing orbs arrive at once. Tlatoāni peeks over the edge.',
    cap: 'Mācron collects each new prime along the way. Two at once was not in the plan.',
    art: () => at(268, 62, 0.62, head('oh', 'calm')) + `<g fill="${P.cream}" stroke="${P.edge}" stroke-width="2">${[14, 78, 142, 206, 270, 334].map((x) => `<rect x="${x}" y="140" width="54" height="20" rx="8"/>`).join('')}</g>`
      + `<g fill="${P.gill}">${[41, 105].map((x) => `<circle cx="${x}" cy="130" r="4" opacity=".35"/>`).join('')}</g>` + at(128, 26, 0.88, macron({ face: 'oops', left: 'up', right: 'up' }))
      + `<g class="bob"><circle cx="140" cy="60" r="11" fill="${P.gill}"/><circle cx="205" cy="58" r="11" fill="${P.teal}"/></g>`,
  },
  fog: {
    h: 216, alt: 'Tlatoāni sits at a chessboard, puzzled. The other side of the table is a bank of fog. Mācron pokes the fog with a stick.',
    cap: 'No opponent, only fog. Mācron’s method is to poke it and see what falls over.',
    art: () => ground(206) + at(6, 14, 0.86, tlatoani({ mood: 'puzzled', look: 'side', arm: 'chin' }))
      + `<g><path d="M150 150 H330" stroke="${P.woodDark}" stroke-width="10" stroke-linecap="round"/><path d="M172 154 V206 M306 154 V206" stroke="${P.wood}" stroke-width="9" stroke-linecap="round"/>${[0, 1, 2, 3, 4, 5].map((i) => `<rect x="${186 + i * 18}" y="139" width="18" height="7" fill="${i % 2 ? P.cream : P.dark}"/>`).join('')}<g fill="${P.cream}" stroke="${P.edge}" stroke-width="1.5"><path d="M196 139 l3 -16 a6 6 0 1 1 6 0 l3 16z"/><path d="M220 139 l3 -22 a6 6 0 1 1 6 0 l3 22z"/></g></g>`
      + `<g class="drift" fill="#9FB3B8"><circle cx="318" cy="112" r="30" opacity=".5"/><circle cx="350" cy="92" r="38" opacity=".42"/><circle cx="386" cy="118" r="32" opacity=".5"/><circle cx="346" cy="138" r="30" opacity=".4"/></g>`
      + at(236, 146, 0.44, macron({ face: 'look', right: 'up' })) + `<path d="M273 172 L316 138" stroke="${P.woodDark}" stroke-width="4" stroke-linecap="round"/>`,
  },
  tracks: {
    h: 150, alt: 'Mācron walks backwards along a line of small footprints, studying them. Tlatoāni peeks from below.',
    cap: 'Every step leaves a footprint. Mācron checks them all, in reverse.',
    art: () => `<g fill="${P.teal}" opacity=".6">${[30, 66, 102, 138, 174].map((x, i) => `<ellipse cx="${x}" cy="${i % 2 ? 128 : 138}" rx="8" ry="4.5" opacity="${0.35 + i * 0.15}"/>`).join('')}</g>` + at(186, 20, 0.86, macron({ face: 'focus', right: 'up' }))
      + `<circle cx="272" cy="50" r="17" fill="${P.cyan}" fill-opacity=".25" stroke="${P.teal}" stroke-width="4"/><path d="M262 64 L258 72" stroke="${P.teal}" stroke-width="5" stroke-linecap="round"/>` + at(288, 64, 0.6, head('smirk', 'calm')) + ground(146),
  },
  building: {
    h: 206, alt: 'Mācron sits on an unfinished bridge and holds a plank that is slightly too short. Tlatoāni watches, amused.',
    cap: 'Not finished. Mācron is sure the plank fits. Tlatoāni is waiting for Lean’s opinion.',
    art: () => at(196, 4, 0.84, tlatoani({ mood: 'smirk', look: 'calm' })) + `<g stroke="${P.woodDark}" stroke-width="2" fill="${P.wood}"><rect x="8" y="158" width="84" height="13" rx="4"/><rect x="166" y="158" width="46" height="13" rx="4"/><rect x="22" y="171" width="11" height="30"/><rect x="174" y="171" width="11" height="30"/></g>`
      + at(22, 48, 0.86, macron({ face: 'happy', right: 'up' })) + `<rect class="wobble" x="92" y="84" width="62" height="12" rx="4" fill="${P.cream}" stroke="${P.edge}" stroke-width="2"/>` + ground(202),
  },
  lost: {
    h: 214, alt: 'Mācron hangs upside down from a vine, waving. Tlatoāni looks up, puzzled.',
    cap: 'This page is not here. Mācron says it was like that already.',
    art: () => `<path d="M250 0 C262 22 240 34 252 60" fill="none" stroke="${P.leaf}" stroke-width="5" stroke-linecap="round"/><g fill="${P.leaf}"><ellipse cx="262" cy="20" rx="10" ry="5"/><ellipse cx="240" cy="40" rx="10" ry="5"/></g><g class="swing">${`<g transform="translate(302 176) rotate(180) scale(.98)">${macron({ face: 'happy', left: 'up' })}</g>`}</g>` + at(20, 10, 0.86, tlatoani({ mood: 'puzzled', look: 'side', arm: 'chin' })) + ground(208),
  },
};

export const sceneNames = Object.keys(SCENES);
/** One scene as a figure. The caption is real text, so nothing is written inside the picture. */
export function scene(name) {
  const s = SCENES[name];
  return `<figure class="cast"><svg viewBox="0 0 420 ${s.h}" role="img" aria-label="${s.alt}">${s.art()}</svg><figcaption>${s.cap}</figcaption></figure>`;
}
