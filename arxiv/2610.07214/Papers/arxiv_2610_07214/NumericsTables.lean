module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kernel-Verified Fixed-Point Tables for `arXiv:2610.07214`

Internal helper module for `Papers.arxiv_2610_07214.Numerics`, providing computable fixed-point
arithmetic, prime and CVZ/Euler-product literal tables, and kernel-checked `decide`
verifications (`arXiv:2610.07214`).
-/

namespace Papers.arxiv_2610_07214.NumericsCVZ

@[expose] public section

/-! ### Computable Fixed-Point Arithmetic and Literal Tables -/

/-- Strict evaluation helper on `ℤ`. -/
def strictZ {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with | Int.ofNat n => k (Int.ofNat n) | Int.negSucc n => k (Int.negSucc n)

/-- Strict evaluation helper on `ℕ`. -/
def strictN {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with | 0 => k 0 | n + 1 => k (n + 1)

lemma strictZ_eq {α : Type} (x : ℤ) (k : ℤ → α) : strictZ x k = k x := by cases x <;> rfl
lemma strictN_eq {α : Type} (x : ℕ) (k : ℕ → α) : strictN x k = k x := by cases x <;> rfl

/-- Fixed-point scaled integer multiplication `(x * y) / D`. -/
def fpMul (D x y : ℤ) : ℤ := (x * y) / D

/-- Tail-recursive helper for fixed-point polynomial evaluation. -/
def fpPolyAux (D : ℤ) (c : ℕ → ℤ) (u : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | fuel + 1, m, p, acc =>
    strictZ (fpMul D p u) fun p1 ↦
    strictZ (acc + fpMul D (c m) p) fun acc1 ↦ fpPolyAux D c u fuel (m + 1) p1 acc1

/-- Fixed-point polynomial evaluation `\sum_{m < M} c(m) (u / D)^m` scaled by `D`. -/
def fpPoly (D : ℤ) (c : ℕ → ℤ) (u : ℤ) (M : ℕ) : ℤ := fpPolyAux D c u M 0 D 0

/-- Tail-recursive integer sum `\sum_{k < n} f k`. -/
def sumIntAux (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => strictZ (acc + f n) (sumIntAux f n)

/-- Compute integer sum `\sum_{k < n} f k`. -/
def sumInt (f : ℕ → ℤ) (n : ℕ) : ℤ := sumIntAux f n 0

/-- Multiplicative binomial coefficient helper. -/
def chooseAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, num, den, acc => strictN ((acc * num) / den) (chooseAux fuel (num - 1) (den + 1))

/-- Fast binomial coefficient `Nat.choose n k`. -/
def chooseFast (n k : ℕ) : ℕ := if k > n then 0 else chooseAux (min k (n - k)) n 1 1

/-- Integer coefficient `c_m(N)` of the CVZ Chebyshev acceleration polynomial `P_N`. -/
def cvzCoeffZ (N m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m * sumInt
    (fun k ↦ (chooseFast (2 * N) (2 * k) : ℤ) * (chooseFast (N - k) (m - k) : ℤ))
    (min (N + 1) (m + 1))

/-- Normalization denominator `d_N = P_N(-1)` for the CVZ acceleration scheme. -/
def cvzDenomZ (N : ℕ) : ℤ :=
  sumInt (fun m ↦ (-1 : ℤ) ^ m * cvzCoeffZ N m) (N + 1)

/-- Certificate checker verifying `P_N(X) - P_N(-1) = (X + 1) Q(X)` on coefficient list `cs`. -/
def checkQuotAux (P : ℕ → ℤ) : ℕ → ℕ → List ℤ → Bool
  | _, _, [] => true
  | 0, _, _ => true
  | _ + 1, k, [c] => c == -P (k + 1)
  | fuel + 1, k, c1 :: c2 :: cs =>
    if c1 == -P (k + 1) - c2 then checkQuotAux P fuel (k + 1) (c2 :: cs) else false

/-- Tail-recursive weighted alternating sum over quotient coefficients. -/
def sumQuotListAux (D s : ℤ) : ℕ → List ℤ → ℤ → ℤ
  | _, [], acc => acc
  | k, c :: cs, acc =>
    strictZ (acc + (c * D) / ((k + 1 : ℤ) ^ s.toNat)) (sumQuotListAux D s (k + 1) cs)

/-- Fixed-point sum `\sum_k (c_k * D) / (k + 1)^s` for the CVZ eta approximation. -/
def sumQuotListZ (D : ℤ) (s : ℕ) (k : ℕ) (cs : List ℤ) : ℤ := sumQuotListAux D s k cs 0

/-- Trial-division primality helper. -/
def noDivAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, n =>
    if d * d > n then true else if n % d == 0 then false else noDivAux fuel (d + 1) n

/-- Boolean primality predicate for small naturals. -/
def isPrimeBool (n : ℕ) : Bool := if n < 2 then false else noDivAux n 2 n

/-- List of all primes `< 200`. -/
def primes200 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199]

/-- Recursive Euler-prefix helper for `\prod_{p \in ps} (1 - p^{-s})`. -/
def prodEulerPrefixAux (s : ℕ) : List ℕ → ℤ → ℤ
  | [], acc => acc
  | p :: ps, acc => strictZ (acc - acc / ((p : ℤ) ^ s)) (prodEulerPrefixAux s ps)

/-- Fixed-point finite Euler product `D \prod_{p \in ps} (1 - p^{-s})`. -/
def prodEulerPrefixZ (D : ℤ) (s : ℕ) (ps : List ℕ) : ℤ := prodEulerPrefixAux s ps D

/-- Scaled Taylor coefficient `(-1)^{m-1} D / m` for `\log(1 + u)`. -/
def log1pCoeffZ (D : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 0 else ((-1 : ℤ) ^ (m - 1) * D) / (m : ℤ)

/-- Trial-division helper computing the Möbius function. -/
def moebiusAux : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, _ => 0
  | _, _, 0, _ => 0
  | _, _, 1, acc => acc
  | fuel + 1, d, n, acc =>
    if d * d > n then -acc
    else if n % d == 0 then
      if n % (d * d) == 0 then 0 else moebiusAux fuel (d + 1) (n / d) (-acc)
    else moebiusAux fuel (d + 1) n acc

/-- Computable Möbius function `\mu(n)`. -/
def moebiusNat (n : ℕ) : ℤ := moebiusAux (2 * n + 1) 2 n 1

/-- Fixed-point prime zeta tail `P_{> 200}(s)` computed via Möbius inversion from `lzTable`. -/
def primeZetaTailFromTableZ (S s : ℕ) (lzTable : List ℤ) : ℤ :=
  sumInt (fun m ↦
    if m = 0 then 0 else (moebiusNat m * (lzTable[m * s]?.getD 0)) / (m : ℤ)) (S / s + 1)

/-- Scaled coefficient of `P_{> 200}(n)` in the Taylor expansion of `\log e_j`. -/
def eLogCoeffZ (D : ℤ) (j R n : ℕ) : ℤ :=
  sumInt (fun r ↦
    if r = 0 then 0
    else if r < n ∧ n ≤ 2 * r then
      -((chooseFast r (n - r) * j ^ (n - r) : ℕ) : ℤ) * D / (r : ℤ)
    else 0) (min R n + 1)

/-- Scaled exponential series coefficient `D / m!`. -/
def expCoeffZ (D : ℤ) (m : ℕ) : ℤ := D / (Nat.factorial m : ℤ)

/-- Recursive Euler-prefix helper for `\prod (1 - j / (p (p - 1)))`. -/
def prodEPrelimAux (j minP : ℕ) : List ℕ → ℤ → ℤ
  | [], acc => acc
  | p :: ps, acc =>
    if minP ≤ p then
      strictZ (acc - (acc * (j : ℤ)) / ((p * (p - 1) : ℕ) : ℤ)) (prodEPrelimAux j minP ps)
    else prodEPrelimAux j minP ps acc

/-- Fixed-point Euler prefix `D \prod_{p \in ps,\, minP \le p} (1 - j / (p (p - 1)))`. -/
def prodEPrelimZ (j minP : ℕ) (D : ℤ) (ps : List ℕ) : ℤ := prodEPrelimAux j minP ps D

/-- Recursive Euler-prefix helper for `\prod (1 - j / p^2)`. -/
def prodDPrelimAux (j minP : ℕ) : List ℕ → ℤ → ℤ
  | [], acc => acc
  | p :: ps, acc =>
    if minP ≤ p then
      strictZ (acc - (acc * (j : ℤ)) / ((p * p : ℕ) : ℤ)) (prodDPrelimAux j minP ps)
    else prodDPrelimAux j minP ps acc

/-- Fixed-point Euler prefix `D \prod_{p \in ps,\, minP \le p} (1 - j / p^2)`. -/
def prodDPrelimZ (j minP : ℕ) (D : ℤ) (ps : List ℕ) : ℤ := prodDPrelimAux j minP ps D

/-- Fixed-point approximation to `e_j` from prime list `ps` and tail table `pzTable`. -/
def eFactorFromTableZ (D : ℤ) (R S E minP j : ℕ) (ps : List ℕ) (pzTable : List ℤ) : ℤ :=
  let pref := prodEPrelimZ j minP D ps
  let logTail := sumInt (fun n ↦
    if 2 ≤ n then fpMul D (eLogCoeffZ D j R n) (pzTable[n]?.getD 0) else 0) (S + 1)
  fpMul D pref (fpPoly D (expCoeffZ D) logTail E)

/-- Fixed-point approximation to `d_j` from prime list `ps` and tail table `pzTable`. -/
def dFactorFromTableZ (D : ℤ) (S E j : ℕ) (ps : List ℕ) (pzTable : List ℤ) : ℤ :=
  let pref := prodDPrelimZ j 5 D ps
  let logTail := sumInt (fun r ↦
    if 1 ≤ r then fpMul D ((-((j : ℤ) ^ r) * D) / (r : ℤ)) (pzTable[2 * r]?.getD 0) else 0)
    (S / 2 + 1)
  fpMul D pref (fpPoly D (expCoeffZ D) logTail E)

/-- Compute fixed-point entry for `\log \zeta_{> 200}(s)`. -/
def computeLzEntry (D : ℤ) (M : ℕ) (ps : List ℕ) (qList : List ℤ) (dN : ℤ) (s : ℕ) : ℤ :=
  if s < 2 then 0
  else
    let eta := sumQuotListZ D s 0 qList / dN
    let zeta := (eta * (2 : ℤ) ^ (s - 1)) / ((2 : ℤ) ^ (s - 1) - 1)
    let zt := fpMul D zeta (prodEulerPrefixZ D s ps)
    fpPoly D (log1pCoeffZ D) (zt - D) (M + 1)

/-- Compute fixed-point entry for the prime zeta tail `P_{> 200}(s)`. -/
def computePzEntry (S : ℕ) (lzTable : List ℤ) (s : ℕ) : ℤ :=
  if s < 2 then 0 else primeZetaTailFromTableZ S s lzTable

/-- Compute fixed-point entry for `e_j` (handling `j = 0`). -/
def computeEEntry (D : ℤ) (R S E : ℕ) (ps : List ℕ) (pzTable : List ℤ) (j : ℕ) : ℤ :=
  if j = 0 then D else eFactorFromTableZ D R S E 5 j ps pzTable

/-- Compute fixed-point entry for `d_j` (handling `j = 0`). -/
def computeDEntry (D : ℤ) (S E : ℕ) (ps : List ℕ) (pzTable : List ℤ) (j : ℕ) : ℤ :=
  if j = 0 then D else dFactorFromTableZ D S E j ps pzTable

/-- Certified literal value of `cvzDenomZ 80`. -/
def cvzDenom80Lit : ℤ := 8771616955900347725453582478444206703138404016040525014107137
/-- Certified coefficient list for the degree-80 CVZ quotient polynomial. -/
def qList80Lit : List ℤ := [
  8771616955900347725453582478444206703138404016040525014107136,
  -8771616955900347725453582478444206703138404016040525014094336,
  8771616955900347725453582478444206703138404016040524986791936,
  -8771616955900347725453582478444206703138404016040501703305216,
  8771616955900347725453582478444206703138404016029872791617536,
  -8771616955900347725453582478444206703138404013014096248766464,
  8771616955900347725453582478444206703138403430420900470718464,
  -8771616955900347725453582478444206703138321944198967910334464,
  8771616955900347725453582478444206703129696627607406393688064,
  -8771616955900347725453582478444206702415317465200429014974464,
  8771616955900347725453582478444206654897823494151060003487744,
  -8771616955900347725453582478444204063034515982367295740575744,
  8771616955900347725453582478444086133254024196206021778079744,
  -8771616955900347725453582478439546018135521954821837720387584,
  8771616955900347725453582478289866349863630599981356961234944,
  -8771616955900347725453582474020382846604715816393574755336192,
  8771616955900347725453582367713686747315204571818755717332992,
  -8771616955900347725453580039199102668759920840383147269947392,
  8771616955900347725453534866016171544787416450532343390666752,
  -8771616955900347725452754006102972371936956499654720714964992,
  8771616955900347725440662690677819026183295875680455744290816,
  -8771616955900347725272142615065925705574785437014741867298816,
  8771616955900347723149074685739768628394841031076075920162816,
  -8771616955900347698878408270486541056227592517968544049135616,
  8771616955900347446231098830855868935316393900141736221474816,
  -8771616955900345043916110787739078025623625328348546363031552,
  8771616955900324118774246611269292952507880981281168636772352,
  -8771616955900156717639333199511012367581926204742146826698752,
  8771616955898923819150899487717234189510381350517740742377472,
  -8771616955890546374612431580356244173721154609653536786481152,
  8771616955837924663664021301237889938950181217038723463512064,
  -8771616955531822696222184669666289419394016585223310162264064,
  8771616953880147496900607845144528282622211592719309224280064,
  -8771616945600981183098466112157127004034590483440512914161664,
  8771616906996369863868286354566180392464041131921911331160064,
  -8771616739342057848925791407314069393643369662469698742124544,
  8771616060460160605320618205412915701235721106589260441452544,
  -8771613494733982499907212783344431105864645039048529536876544,
  8771604436370191588795042482694223387049288059541570111668224,
  -8771574537435161448620606245583048259211186700609508232658944,
  8771482210280723439816128776680881519513657251097147531591680,
  -8771215320584064335774278821408132136467501660817514068705280,
  8770492743143711890580079200678296027118787816566458238894080,
  -8768659709483808232073753924780336955742242053530674475827200,
  8764301226627893106753855110458700731168229635779445684961280,
  -8754585237879426130759833483925974585600992965196931166896128,
  8734275896850021916725507341508068762927003269163246973616128,
  -8694465685470489703079635369822729689792538909607857779376128,
  8621288231132060094575315442922178788254582711846175273648128,
  -8495163740086317331506224586374879611860949812190441403056128,
  8291377138190589933723075359977849548669782957352752615784448,
  -7982789389251224043078819105678328194973199484680655442280448,
  7545028053097134790443445875624600927350600301453882790248448,
  -6963548844318872839773063320987197160546242141092282890190848,
  6240775622192622003893055098867807431714656764194219463016448,
  -5400694919644545969795991330439465875334592226041474515468288,
  4488445121993401627750434632097878760539637973703792984588288,
  -3563873366199787241028901620644085764827565103146366337548288,
  2690312465898234337712694568442915830947882459930039091724288,
  -1921912960374399884730511572504120547952455397839710388748288,
  1293633364681382302586256064060046757738547388248206331609088,
  -816954630650641419236055434431701923000993553576424361689088,
  482041877315116943365300782773077267280587908917178650329088,
  -264635655721313626457199477467821490767227444726948291411968,
  134587790392933738808677264574839996499516005640715515199488,
  -63119625403884898941725522534188985696222706736796536930304,
  27162359881983157856687345587990524327459596601237023227904,
  -10666646555360520941006045245036948962685318267248998088704,
  3798823425256847924477294710094839480749883431464441217024,
  -1218213274180126613284009837555500341869669262765959675904,
  348815527496725538454453022325905922830682413331877199872,
  -88282789503497766554675732775533007326041463546416463872,
  19505790487803022574140119624997499911354779249904975872,
  -3703649570829038883949981582285893484097526891934646272,
  592031089108293060785128145304071369077759053106511872,
  -77465455621050261571826207805869376365765230631845888,
  7965914674272086355669184180720100598634660325490688,
  -603600176217662905218121835911824887117900140249088,
  29960783565283509823175539070683801902946617131008,
  -730750818665451459101842416358141509827966271488
]
/-- Certified table of scaled `\log \zeta_{> 200}(s)` values for `0 ≤ s ≤ 32`. -/
def lzTable32Lit : List ℤ := [
  0, 0, 74782273610135102687393413306201722170762576505426276415348171,
  190716084440541431886498668809957452137610741467339675090249,
  622654985772318974113125023637890572646196119378276971142,
  2258849551774451817332609561542008056984607273719388901,
  8687678989493893828708769168266068825817312553975098,
  34673472675987444346086747160331869281578180117323,
  141965249473988492801277582823477075807718555015, 592241947228320430679281514884093375634930992,
  2506473371978035522057635479628626868364046, 10730127990544286382118097666121314830382,
  46369481471896920562026002800277102163, 201973356452848395634594030567672205,
  885727922017034471509887145111820, 3907256654480810987693857353025,
  17326416855407674345924756722, 77191278254783723338333649, 345343083752809798304089,
  1550920182442753239495, 6989445098460803183, 31600125769239179, 143291989662285, 651551677202,
  2970197145, 13561189, 50781, -11095, -11374, -11383, -11385, -11386, -11389
]
/-- Certified table of scaled prime zeta tail values `P_{> 200}(s)` for `0 ≤ s ≤ 32`. -/
def pzTable32Lit : List ℤ := [
  0, 0, 74781962279746323530907105187845085820841316624456104807449703,
  190716080096701739725569345014647856970732381107850700051423,
  622654985701336349360674283413286141045717691521794866757,
  2258849551773198580646619241362094412307797062330041733,
  8687678989493870643968033219690673451564975815991596,
  34673472675987443903222786151814622993259351148353,
  141965249473988492792614374395773238633766110939, 592241947228320430679108843342216970735782645,
  2506473371978035522057631984906077637966249, 10730127990544286382118097594475319999239,
  46369481471896920562026002798792003590, 201973356452848395634594030567646814,
  885727922017034471509887145117507, 3907256654480810987693857358717,
  17326416855407674345924762416, 77191278254783723338333649, 345343083752809798304089,
  1550920182442753239495, 6989445098460803183, 31600125769239179, 143291989662285, 651551677202,
  2970197145, 13561189, 50781, -11095, -11374, -11383, -11385, -11386, -11389
]
/-- Certified table of scaled `e_j` values for `0 ≤ j ≤ 16`. -/
def eVals16Lit : List ℤ := [
  100000000000000000000000000000000000000000000000000000000000000000,
  89749395268608549133134733043139939626791342452408675200857830162,
  80266051892495809992593797779094823978796499643190612392008136718,
  71507113231227470751357166262017076393684043567056503516117418465,
  63431586376089454440132893536928624778713909405381313054277151927,
  56000276999170950874527991943041449943590935465328641749388810985,
  49175726078936790047888268685560245417514906673340073585482068473,
  42922148456862350184512344024537999473179608285033903066998865636,
  37205373180644053834809168080442786813087308803946670497555020730,
  31992785590421508731495395579645640142540580635769205522163572829,
  27253271105353761923914367883370146129978629335215885409387499117,
  22957160668782217572756905457734275772859332864326074626402593520,
  19076177811086778669842221942293163640167977882490088712335712647,
  15583387290199965186084981556139020838240359125628354842096146100,
  12453145270586386518400870055679654928315003612213302451554976392,
  9661051002322251855021415034755178305362338492897554437362723873,
  7183899962721831983496914641200252197308543309317966209184560057
]
/-- Certified table of scaled `d_j` values for `0 ≤ j ≤ 4`. -/
def dVals4Lit : List ℤ := [
  100000000000000000000000000000000000000000000000000000000000000000,
  91189065278103994299491516888754875013922897205021893961048128681,
  82963054012948629577593863798118102832530149056928411133120055852,
  75292188543485579000656799453852124343190812367353708201158545462,
  68147893096101274403077797509707191495192221015205354752926805738
]
/-- Certified scaled Artin constant literal. -/
def artinValLit : ℤ := 37395581361920228805472805434641641511163059355170281333690762580
/-- Certified scaled `\rho_1` literal. -/
def rhoZ1Lit : ℤ := 10250604731391450866865266956860060373208657547591324799142169838
/-- Certified scaled `\rho_2` literal. -/
def rhoZ2Lit : ℤ := 767261355278711726324331692814944725213814738373261990292476394
/-- Certified scaled `\rho_3` literal. -/
def rhoZ3Lit : ℤ := 42856640434311827020027945847576662331428005289308057333501203
/-- Certified scaled `\rho_4` literal. -/
def rhoZ4Lit : ℤ := 1863731720234857728082990869504569591363186664272538424977727
/-- Certified scaled `\rho_{16}` literal. -/
def rhoZ16Lit : ℤ := 428090970091766740245724152834509775357
/-- Certified scaled `\rho_4^{\mathbb{Z}}` literal. -/
def rhoZ4IntLit : ℤ := 1201887434758668047714927987811061918277067273412902820444278

/-- Common decimal scale factor `10 ^ 65`. -/
def scaleD : ℤ := 10 ^ 65

/-- Inclusion--exclusion integer sum for `\rho_r` computed from `eVals16Lit`. -/
def rhoZ (r : ℕ) : ℤ :=
  sumInt (fun j ↦ (-1 : ℤ) ^ j * (chooseFast r j : ℤ) * (eVals16Lit[j]?.getD 0)) (r + 1)

/-- Inclusion--exclusion integer sum for `\rho_4^{\mathbb{Z}}` computed from `dVals4Lit`. -/
def rhoZ4Int : ℤ :=
  sumInt (fun j ↦ (-1 : ℤ) ^ j * (chooseFast 4 j : ℤ) * (dVals4Lit[j]?.getD 0)) 5

private theorem checkQuot_80_0 : checkQuotAux (cvzCoeffZ 80) 40 0 qList80Lit = true := by decide
private theorem checkQuot_80_1 :
    checkQuotAux (cvzCoeffZ 80) 40 40 (qList80Lit.drop 40) = true := by decide
theorem qList80Lit_length : qList80Lit.length = 80 := by decide

private def checkLzRange (lo count : ℕ) : Bool :=
  (List.range count).all fun i ↦
    computeLzEntry scaleD 32 primes200 qList80Lit cvzDenom80Lit (lo + i) ==
      lzTable32Lit[lo + i]?.getD 0

private theorem lz_chk_0 : checkLzRange 0 11 = true := by decide
private theorem lz_chk_1 : checkLzRange 11 11 = true := by decide
private theorem lz_chk_2 : checkLzRange 22 11 = true := by decide

theorem lzTable32_getElem? (s : ℕ) (hs : s ≤ 32) :
    lzTable32Lit[s]?.getD 0 =
      computeLzEntry scaleD 32 primes200 qList80Lit cvzDenom80Lit s := by
  rcases (by omega : s < 11 ∨ (11 ≤ s ∧ s < 22) ∨ (22 ≤ s ∧ s ≤ 32))
    with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [checkLzRange] using
      (beq_iff_eq.mp (List.all_eq_true.mp lz_chk_0 s (List.mem_range.mpr h))).symm
  · simpa [checkLzRange, show 11 + (s - 11) = s by omega] using
      (beq_iff_eq.mp (List.all_eq_true.mp lz_chk_1 (s - 11) (List.mem_range.mpr (by omega)))).symm
  · simpa [checkLzRange, show 22 + (s - 22) = s by omega] using
      (beq_iff_eq.mp (List.all_eq_true.mp lz_chk_2 (s - 22) (List.mem_range.mpr (by omega)))).symm

private theorem pz_chk :
    ((List.range 33).all fun s ↦
      computePzEntry 32 lzTable32Lit s == pzTable32Lit[s]?.getD 0) = true := by decide

theorem pzTable32_getElem? (s : ℕ) (hs : s ≤ 32) :
    pzTable32Lit[s]?.getD 0 = computePzEntry 32 lzTable32Lit s := by
  simpa using (beq_iff_eq.mp (List.all_eq_true.mp pz_chk s (List.mem_range.mpr (by omega)))).symm

private def checkERange (lo count : ℕ) : Bool :=
  (List.range count).all fun i ↦
    computeEEntry scaleD 16 32 28 primes200 pzTable32Lit (lo + i) ==
      eVals16Lit[lo + i]?.getD 0

private theorem e_chk_0 : checkERange 0 9 = true := by decide
private theorem e_chk_1 : checkERange 9 8 = true := by decide

theorem eVals16_getElem? (j : ℕ) (hj : j ≤ 16) :
    eVals16Lit[j]?.getD 0 = computeEEntry scaleD 16 32 28 primes200 pzTable32Lit j := by
  rcases (by omega : j < 9 ∨ (9 ≤ j ∧ j ≤ 16)) with h | ⟨h1, h2⟩
  · simpa [checkERange] using
      (beq_iff_eq.mp (List.all_eq_true.mp e_chk_0 j (List.mem_range.mpr h))).symm
  · simpa [checkERange, show 9 + (j - 9) = j by omega] using
      (beq_iff_eq.mp (List.all_eq_true.mp e_chk_1 (j - 9) (List.mem_range.mpr (by omega)))).symm

private theorem d_chk :
    ((List.range 5).all fun j ↦
      computeDEntry scaleD 32 28 primes200 pzTable32Lit j == dVals4Lit[j]?.getD 0) = true := by
  decide

theorem dVals4_getElem? (j : ℕ) (hj : j ≤ 4) :
    dVals4Lit[j]?.getD 0 = computeDEntry scaleD 32 28 primes200 pzTable32Lit j := by
  simpa using (beq_iff_eq.mp (List.all_eq_true.mp d_chk j (List.mem_range.mpr (by omega)))).symm

theorem artinVal_eq :
    eFactorFromTableZ scaleD 16 32 28 2 1 primes200 pzTable32Lit = artinValLit := by decide
theorem rhoZ1_eq : rhoZ 1 = rhoZ1Lit := by decide
theorem rhoZ2_eq : rhoZ 2 = rhoZ2Lit := by decide
theorem rhoZ3_eq : rhoZ 3 = rhoZ3Lit := by decide
theorem rhoZ4_eq : rhoZ 4 = rhoZ4Lit := by decide
theorem rhoZ16_eq : rhoZ 16 = rhoZ16Lit := by decide
theorem rhoZ4Int_eq : rhoZ4Int = rhoZ4IntLit := by decide
theorem primes200_nodup : primes200.Nodup := by decide

private def checkPrimesRange (lo count : ℕ) : Bool :=
  (List.range count).all fun i ↦ decide ((lo + i) ∈ primes200) == isPrimeBool (lo + i)

private theorem primes200_check : checkPrimesRange 0 200 = true := by decide
private theorem primes200_all_lt200 :
    primes200.all (fun p ↦ decide (p < 200)) = true := by decide
private theorem no_prime_200_to_210 :
    (List.range 11).all (fun i ↦ !isPrimeBool (200 + i)) = true := by decide

private lemma sumIntAux_eq (f : ℕ → ℤ) :
    ∀ n : ℕ, ∀ acc : ℤ, sumIntAux f n acc = acc + ∑ k ∈ Finset.range n, f k
  | 0, acc => by simp [sumIntAux]
  | n + 1, acc => by
    simp only [sumIntAux, strictZ_eq]; rw [sumIntAux_eq f n, Finset.sum_range_succ]; ring

lemma sumInt_eq (f : ℕ → ℤ) (n : ℕ) : sumInt f n = ∑ k ∈ Finset.range n, f k := by
  simpa [sumInt] using sumIntAux_eq f n 0

private lemma sumInt_add (f : ℕ → ℤ) (a b : ℕ) :
    sumInt f (a + b) = sumInt f a + sumInt (fun i ↦ f (a + i)) b := by
  simp only [sumInt_eq, Finset.sum_range_add]

/-- Alternating partial sum slice of `cvzDenomZ N` starting at `lo` of length `count`. -/
def cvzDenomSlice (N lo count : ℕ) : ℤ :=
  sumInt (fun i ↦ (-1 : ℤ) ^ (lo + i) * cvzCoeffZ N (lo + i)) count

private theorem cvzDenomSlice_0 :
    cvzDenomSlice 80 0 27 = 23606679335867174913750630523034759356377334785 := by
  decide

private theorem cvzDenomSlice_1 :
    cvzDenomSlice 80 27 27 =
      1808068111581451279001183290282095791961638840188885746581504 := by
  decide

private theorem cvzDenomSlice_2 :
    cvzDenomSlice 80 54 27 =
      6963548844318872839773063320987197160546242141092282890190848 := by
  decide

theorem cvzDenomZ_80_eq : cvzDenomZ 80 = cvzDenom80Lit := by
  have h1 : cvzDenomZ 80 =
      cvzDenomSlice 80 0 27 + cvzDenomSlice 80 27 27 + cvzDenomSlice 80 54 27 := by
    let f : ℕ → ℤ := fun m ↦ (-1 : ℤ) ^ m * cvzCoeffZ 80 m
    have ha : sumInt f (27 + 27 + 27) =
        sumInt f 27 + sumInt (fun i ↦ f (27 + i)) 27 + sumInt (fun i ↦ f (54 + i)) 27 := by
      rw [sumInt_add f (27 + 27) 27, sumInt_add f 27 27]
    simpa [cvzDenomZ, cvzDenomSlice, f] using ha
  rw [h1, cvzDenomSlice_0, cvzDenomSlice_1, cvzDenomSlice_2, cvzDenom80Lit]
  norm_num

private lemma checkQuotAux_add (P : ℕ → ℤ) :
    ∀ a b k : ℕ, ∀ cs : List ℤ,
      checkQuotAux P a k (cs.drop k) = true →
      checkQuotAux P b (k + a) (cs.drop (k + a)) = true →
      checkQuotAux P (a + b) k (cs.drop k) = true
  | 0, _, _, _, _, hb => by simpa using hb
  | a + 1, b, k, cs, ha, hb => by
    rw [show a + 1 + b = a + b + 1 by omega]
    cases hdrop : cs.drop k with
    | nil => simp [checkQuotAux]
    | cons c1 rest =>
      rw [hdrop] at ha
      cases rest with
      | nil => simpa [checkQuotAux] using ha
      | cons c2 rest2 =>
        change (if c1 == -P (k + 1) - c2 then
          checkQuotAux P a (k + 1) (c2 :: rest2) else false) = true at ha
        split_ifs at ha with hc
        have hdrop1 : cs.drop (k + 1) = c2 :: rest2 := by
          rw [← List.drop_drop, hdrop]; rfl
        have ih := checkQuotAux_add P a b (k + 1) cs (by simpa [hdrop1] using ha)
          (by simpa [show (k + 1) + a = k + (a + 1) by omega] using hb)
        simp only [checkQuotAux, hc, ↓reduceIte]
        simpa [hdrop1] using ih

theorem checkQuot_80_all : checkQuotAux (cvzCoeffZ 80) 80 0 qList80Lit = true := by
  simpa using checkQuotAux_add (cvzCoeffZ 80) 40 40 0 qList80Lit checkQuot_80_0 checkQuot_80_1

private lemma noDivAux_eq :
    ∀ fuel d n : ℕ, 2 ≤ d → n ≤ d + fuel →
      (noDivAux fuel d n = true ↔ ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n)
  | 0, d, n, hd, hle => by
    simp only [noDivAux, true_iff]
    intro m hm _ _; have := Nat.mul_le_mul hm hm; have := Nat.mul_le_mul_right d hd; omega
  | fuel + 1, d, n, hd, hle => by
    unfold noDivAux
    split_ifs with h1 h2
    · simp only [true_iff]; intro m hm _ _; have := Nat.mul_le_mul hm hm; omega
    · simp only [false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, Nat.le_of_not_lt h1, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
    · rw [noDivAux_eq fuel (d + 1) n (by omega) (by omega)]
      refine ⟨fun h m hm hmsq hdvd ↦ ?_, fun h m hm hmsq hdvd ↦ h m (by omega) hmsq hdvd⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (beq_iff_eq.not.mp h2)
      · exact h m hlt hmsq hdvd

private lemma isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  unfold isPrimeBool
  split_ifs with hn
  · simp only [false_iff]; exact fun hp ↦ absurd hp.two_le (not_le_of_gt hn)
  · have hn2 : 2 ≤ n := Nat.le_of_not_lt hn
    rw [noDivAux_eq n 2 n le_rfl (by omega), Nat.prime_def_le_sqrt]
    simp only [hn2, true_and]
    exact forall_congr' fun m ↦ forall_congr' fun _ ↦ by rw [Nat.le_sqrt]

lemma primes200_mem_iff (p : ℕ) : p ∈ primes200 ↔ Nat.Prime p ∧ p < 200 := by
  constructor
  · intro hp
    have hlt : p < 200 := decide_eq_true_iff.mp (List.all_eq_true.mp primes200_all_lt200 p hp)
    have hchk := List.all_eq_true.mp primes200_check p (List.mem_range.mpr hlt)
    change (decide ((0 + p) ∈ primes200) == isPrimeBool (0 + p)) = true at hchk
    rw [zero_add, decide_eq_true_iff.mpr hp] at hchk
    exact ⟨(isPrimeBool_eq_true_iff p).mp (beq_iff_eq.mp hchk).symm, hlt⟩
  · rintro ⟨hp, hlt⟩
    have hchk := List.all_eq_true.mp primes200_check p (List.mem_range.mpr hlt)
    change (decide ((0 + p) ∈ primes200) == isPrimeBool (0 + p)) = true at hchk
    rw [zero_add, (isPrimeBool_eq_true_iff p).mpr hp, beq_true] at hchk
    exact decide_eq_true_iff.mp hchk

lemma prime_ge_211_of_ge_200 {q : ℕ} (hq : Nat.Prime q) (hge : 200 ≤ q) : 211 ≤ q := by
  by_contra hlt
  have hmem := List.all_eq_true.mp no_prime_200_to_210 (q - 200) (List.mem_range.mpr (by omega))
  simp only [show 200 + (q - 200) = q by omega, Bool.not_eq_true'] at hmem
  exact absurd ((isPrimeBool_eq_true_iff q).mpr hq) (by simp [hmem])

end

end Papers.arxiv_2610_07214.NumericsCVZ
