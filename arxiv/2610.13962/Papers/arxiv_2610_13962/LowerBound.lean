module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.Defs

/-!
# Exact Rational Lower-Bound Packing of Twenty-Six Disks in the Unit Square

This module formalizes the exact 26-disk rational packing certificate in the unit coordinate
square $Q = [0, 1]^2 \subseteq \mathbb{R}^2$. Each disk center $(x_i, y_i)$ and radius $r_i$ is
given as an exact decimal fraction with common denominator $10^{50}$. All positivity, wall
containment, and pairwise center-separation inequalities hold strictly and are verified by exact
integer arithmetic, yielding the certified lower bound
\[
  L = \frac{263598308491760778318656948544348173039667679824847}{10^{50}} \le S_{26}.
\]

## Main declarations

- `exactPacking26Scale`, `exactPacking26XInt`,
  `exactPacking26YInt`, `exactPacking26RInt`: common decimal
  scale $10^{50}$ and exact integer numerators $(X_i, Y_i, R_i)$ for the 26 disks.
- `exactPacking26XRat`, `exactPacking26YRat`,
  `exactPacking26RRat`, `exactPacking26Center`,
  `exactPacking26Radius`: rational coordinates and real planar centers and radii
  of the 26-disk configuration.
- `exactPacking26RInt_pos`, `exactPacking26_wall_lt_int`,
  `exactPacking26_pairwise_lt_int`, `sum_exactPacking26RInt`:
  exact integer positivity, strict wall-clearance, strict pairwise non-overlap, and radius-sum
  identities.
- `isStrictUnitSquareDiskPacking_exactPacking26`,
  `isUnitSquareDiskPacking_exactPacking26`: strict and standard feasibility of
  the 26-disk configuration in $[0, 1]^2$.
- `sum_exactPacking26RRat`, `radiiSum_exactPacking26`,
  `lowerBound26_le_maxRadiiSum`: exact rational and real evaluations of
  $\sum_{i = 1}^{26} r_i = L$ and the certified lower bound $L \le S_{26}$.

## Source correspondence

- `sections/construction.tex` (`\label{sec:construction}`, `\label{prop:lower-certificate}`):
  - Exact 50-decimal-place 26-disk configuration: `exactPacking26Scale`,
    `exactPacking26XInt`, `exactPacking26YInt`,
    `exactPacking26RInt`, `exactPacking26XRat`,
    `exactPacking26YRat`, `exactPacking26RRat`,
    `exactPacking26Center`, `exactPacking26Radius`.
  - Feasibility and exact sum of radii:
    `isStrictUnitSquareDiskPacking_exactPacking26`,
    `isUnitSquareDiskPacking_exactPacking26`,
    `sum_exactPacking26RRat`, `radiiSum_exactPacking26`,
    `lowerBound26_le_maxRadiiSum`.
- `sections/introduction.tex` (`\eqref{eq:intro-main-bracket}`):
  - Left endpoint $L \le S_{26}$: `lowerBound26_le_maxRadiiSum`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry

/-! ### Exact 50-digit integer numerators and rational/real coordinates -/

section Coordinates

/-- Common decimal denominator $10^{50}$ for the exact 26-disk rational packing certificate. -/
def exactPacking26Scale : ℕ :=
  10 ^ 50

/-- Definitional unfolding of `exactPacking26Scale`. -/
lemma exactPacking26Scale_def : exactPacking26Scale = 10 ^ 50 := by
  rfl

/-- Strict positivity of `exactPacking26Scale`. -/
theorem exactPacking26Scale_pos : 0 < exactPacking26Scale := by
  rw [exactPacking26Scale_def]
  positivity

/-- Exact integer numerators $X_i = 10^{50} x_i$ of the first coordinates of the 26 disk
centers. -/
def exactPacking26XInt : Fin 26 → ℤ :=
  ![59604270190813519400449000768490846542155044867705,
    7886037291596374344145188180772882937124822354475,
    27395283962395241305522093564883661497087381746787,
    88884382058955513142611007445577843105191526398026,
    27478328335082062896161906928239318667018117316744,
    59763479638766282616031353676180669554758779368692,
    8492626245489906988454299724058960632861490533405,
    88922098720928410951352262550025477151387470269612,
    74204944346059244426868310393371899796839001272034,
    74241704950163563250621120151081147187798219426269,
    38692355340960208118467443978624693038404773229286,
    48460080265191596570224120535785449373005261573333,
    27534261677144025929724330959212691260697813789416,
    52996341975319202695325908004618620655404934610332,
    90740790504856453636751995219304553069459848128671,
    90607266272255649813271226774113581891899515932355,
    90760844842904114826567790488354227875964743262877,
    38166584445264603118594466295317758392746262980698,
    76295886365399853494180514682471037762209100625358,
    8463950069577308164592362446196344481241596617955,
    13022110106522437607547745498006070819600604789433,
    68325853497308090926170863993528713641178306006681,
    48259558221054253951664080888282617383767517806781,
    13325857277081159836566246542943334001685863812550,
    76367356938338570363429085167145812208609881636530,
    68208004293259056742857270277349515381755165896280]

/-- Definitional unfolding of `exactPacking26XInt`. -/
lemma exactPacking26XInt_def :
    exactPacking26XInt =
      ![59604270190813519400449000768490846542155044867705,
        7886037291596374344145188180772882937124822354475,
        27395283962395241305522093564883661497087381746787,
        88884382058955513142611007445577843105191526398026,
        27478328335082062896161906928239318667018117316744,
        59763479638766282616031353676180669554758779368692,
        8492626245489906988454299724058960632861490533405,
        88922098720928410951352262550025477151387470269612,
        74204944346059244426868310393371899796839001272034,
        74241704950163563250621120151081147187798219426269,
        38692355340960208118467443978624693038404773229286,
        48460080265191596570224120535785449373005261573333,
        27534261677144025929724330959212691260697813789416,
        52996341975319202695325908004618620655404934610332,
        90740790504856453636751995219304553069459848128671,
        90607266272255649813271226774113581891899515932355,
        90760844842904114826567790488354227875964743262877,
        38166584445264603118594466295317758392746262980698,
        76295886365399853494180514682471037762209100625358,
        8463950069577308164592362446196344481241596617955,
        13022110106522437607547745498006070819600604789433,
        68325853497308090926170863993528713641178306006681,
        48259558221054253951664080888282617383767517806781,
        13325857277081159836566246542943334001685863812550,
        76367356938338570363429085167145812208609881636530,
        68208004293259056742857270277349515381755165896280] := by
  rfl

/-- Exact integer numerators $Y_i = 10^{50} y_i$ of the second coordinates of the 26 disk
centers. -/
def exactPacking26YInt : Fin 26 → ℤ :=
  ![72690571431159574699869297230417048448675982521616,
    49728444620410931586159322586110892848039979837932,
    89481743973125096665863234668843308141815178623731,
    88884382058955513142611007445577843105191526398026,
    10679014462858100659674593230148942155288627163234,
    27162985148600149034566728702106348398191968134567,
    91507373754510093011545700275941039367138509466595,
    11077901279071589048647737449974522848612529730388,
    59521973293973271916128328306238589078408490672048,
    40335878360268096404436217696197986292938954653504,
    29474605904894932681499529478891929242213285170013,
    10306052014158247647252840428060200480862287362646,
    49553176067435683321214269055548335195210937573456,
    49866807550340205649267845504487860461063501890539,
    68594302198678267850584752657860623996769141577231,
    49942836913903934609197715413861396446891367356854,
    31311580997040179510785929885184944499672279340800,
    70260960369902427899354925379874676706188405482491,
    75935240156093177934764813913555325002657960716722,
    8463950069577308164592362446196344481241596617955,
    29460948878182689768429469792136099322845702270487,
    9573232930702159669610542846256256574056421810286,
    89653276664204780387466009875623609067029956955257,
    70230952508915981055297785750454053274254987992824,
    23971052792753654783787428895988666428124941195782,
    90384866595423500482211671669956493225459309674550]

/-- Definitional unfolding of `exactPacking26YInt`. -/
lemma exactPacking26YInt_def :
    exactPacking26YInt =
      ![72690571431159574699869297230417048448675982521616,
        49728444620410931586159322586110892848039979837932,
        89481743973125096665863234668843308141815178623731,
        88884382058955513142611007445577843105191526398026,
        10679014462858100659674593230148942155288627163234,
        27162985148600149034566728702106348398191968134567,
        91507373754510093011545700275941039367138509466595,
        11077901279071589048647737449974522848612529730388,
        59521973293973271916128328306238589078408490672048,
        40335878360268096404436217696197986292938954653504,
        29474605904894932681499529478891929242213285170013,
        10306052014158247647252840428060200480862287362646,
        49553176067435683321214269055548335195210937573456,
        49866807550340205649267845504487860461063501890539,
        68594302198678267850584752657860623996769141577231,
        49942836913903934609197715413861396446891367356854,
        31311580997040179510785929885184944499672279340800,
        70260960369902427899354925379874676706188405482491,
        75935240156093177934764813913555325002657960716722,
        8463950069577308164592362446196344481241596617955,
        29460948878182689768429469792136099322845702270487,
        9573232930702159669610542846256256574056421810286,
        89653276664204780387466009875623609067029956955257,
        70230952508915981055297785750454053274254987992824,
        23971052792753654783787428895988666428124941195782,
        90384866595423500482211671669956493225459309674550] := by
  rfl

/-- Exact integer numerators $R_i = 10^{50} r_i$ of the radii of the 26 disks. -/
def exactPacking26RInt : Fin 26 → ℤ :=
  ![10060036781871140568143376716594623746232803743805,
    7886037291596374344145188180772882937124822354376,
    10518256026874903334136765331156691858184821376170,
    11115617941044486857388992554422156894808473601875,
    10679014462858100659674593230148942155288627163135,
    9989835059275469877589937546986064655806236597064,
    8492626245489906988454299724058960632861490533306,
    11077901279071589048647737449974522848612529730289,
    9601897575825383637309259525872279264197474261352,
    9584232574550473686759025894383657416196920451903,
    11207708895025613340176376897914594176984666757841,
    10306052014158247647252840428060200480862287362547,
    11762968804654179471276234165460156194339717284030,
    13701043012374758363639977829088840591556089556697,
    9259209495143546363248004780695446930540151871229,
    9392733727744350186728773225886418108100484067545,
    9239155157095885173432209511645772124035256737023,
    11514888016002298918072789429581523885447656943590,
    6944019371125837234197274893796297727614338407166,
    8463950069577308164592362446196344481241596617855,
    13022110106522437607547745498006070819600604789333,
    9573232930702159669610542846256256574056421810187,
    10346723335795219612533990124376390932970043044643,
    13325857277081159836566246542943334001685863812450,
    6918067635723448209744075440026236826777610624086,
    9615133404576499517788328330043506774540690325350]

/-- Definitional unfolding of `exactPacking26RInt`. -/
lemma exactPacking26RInt_def :
    exactPacking26RInt =
      ![10060036781871140568143376716594623746232803743805,
        7886037291596374344145188180772882937124822354376,
        10518256026874903334136765331156691858184821376170,
        11115617941044486857388992554422156894808473601875,
        10679014462858100659674593230148942155288627163135,
        9989835059275469877589937546986064655806236597064,
        8492626245489906988454299724058960632861490533306,
        11077901279071589048647737449974522848612529730289,
        9601897575825383637309259525872279264197474261352,
        9584232574550473686759025894383657416196920451903,
        11207708895025613340176376897914594176984666757841,
        10306052014158247647252840428060200480862287362547,
        11762968804654179471276234165460156194339717284030,
        13701043012374758363639977829088840591556089556697,
        9259209495143546363248004780695446930540151871229,
        9392733727744350186728773225886418108100484067545,
        9239155157095885173432209511645772124035256737023,
        11514888016002298918072789429581523885447656943590,
        6944019371125837234197274893796297727614338407166,
        8463950069577308164592362446196344481241596617855,
        13022110106522437607547745498006070819600604789333,
        9573232930702159669610542846256256574056421810187,
        10346723335795219612533990124376390932970043044643,
        13325857277081159836566246542943334001685863812450,
        6918067635723448209744075440026236826777610624086,
        9615133404576499517788328330043506774540690325350] := by
  rfl

/-- Exact rational first coordinate $x_i = X_i / 10^{50}$ of the $i$-th disk center. -/
def exactPacking26XRat (i : Fin 26) : ℚ :=
  (exactPacking26XInt i : ℚ) / 10 ^ 50

/-- Definitional unfolding of `exactPacking26XRat`. -/
lemma exactPacking26XRat_def (i : Fin 26) :
    exactPacking26XRat i = (exactPacking26XInt i : ℚ) / 10 ^ 50 := by
  rfl

/-- Exact rational second coordinate $y_i = Y_i / 10^{50}$ of the $i$-th disk center. -/
def exactPacking26YRat (i : Fin 26) : ℚ :=
  (exactPacking26YInt i : ℚ) / 10 ^ 50

/-- Definitional unfolding of `exactPacking26YRat`. -/
lemma exactPacking26YRat_def (i : Fin 26) :
    exactPacking26YRat i = (exactPacking26YInt i : ℚ) / 10 ^ 50 := by
  rfl

/-- Exact rational radius $r_i = R_i / 10^{50}$ of the $i$-th disk. -/
def exactPacking26RRat (i : Fin 26) : ℚ :=
  (exactPacking26RInt i : ℚ) / 10 ^ 50

/-- Definitional unfolding of `exactPacking26RRat`. -/
lemma exactPacking26RRat_def (i : Fin 26) :
    exactPacking26RRat i = (exactPacking26RInt i : ℚ) / 10 ^ 50 := by
  rfl

/-- Planar center $z_i = (x_i, y_i) \in \mathbb{R}^2$ of the $i$-th disk in the exact 26-disk
configuration. -/
noncomputable def exactPacking26Center (i : Fin 26) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (exactPacking26XRat i : ℝ) (exactPacking26YRat i : ℝ)

/-- Definitional unfolding of `exactPacking26Center`. -/
lemma exactPacking26Center_def (i : Fin 26) :
    exactPacking26Center i =
      planarPoint (exactPacking26XRat i : ℝ) (exactPacking26YRat i : ℝ) := by
  rfl

@[simp, grind =]
lemma exactPacking26Center_apply_zero (i : Fin 26) :
    exactPacking26Center i 0 = (exactPacking26XRat i : ℝ) := by
  rw [exactPacking26Center_def, planarPoint_apply_zero]

@[simp, grind =]
lemma exactPacking26Center_apply_one (i : Fin 26) :
    exactPacking26Center i 1 = (exactPacking26YRat i : ℝ) := by
  rw [exactPacking26Center_def, planarPoint_apply_one]

/-- Real radius $r_i \in \mathbb{R}$ of the $i$-th disk in the exact 26-disk configuration. -/
noncomputable def exactPacking26Radius (i : Fin 26) : ℝ :=
  (exactPacking26RRat i : ℝ)

/-- Definitional unfolding of `exactPacking26Radius`. -/
lemma exactPacking26Radius_def (i : Fin 26) :
    exactPacking26Radius i = (exactPacking26RRat i : ℝ) := by
  rfl

end Coordinates

/-! ### Exact integer feasibility and sum verification -/

section IntegerVerification

/-- Every integer radius numerator $R_i$ of the 26-disk configuration is strictly positive. -/
theorem exactPacking26RInt_pos : ∀ i : Fin 26, 0 < exactPacking26RInt i := by
  decide

/-- Every disk of the 26-disk configuration satisfies the four strict integer wall inequalities
$R_i < X_i$, $R_i < 10^{50} - X_i$, $R_i < Y_i$, and $R_i < 10^{50} - Y_i$. -/
theorem exactPacking26_wall_lt_int :
    ∀ i : Fin 26,
      exactPacking26RInt i < exactPacking26XInt i ∧
        exactPacking26RInt i < (exactPacking26Scale : ℤ) - exactPacking26XInt i ∧
        exactPacking26RInt i < exactPacking26YInt i ∧
        exactPacking26RInt i < (exactPacking26Scale : ℤ) - exactPacking26YInt i := by
  decide

private lemma sq_add_exactPacking26RInt_lt_of_lt {i j : Fin 26} (hij : i < j) :
    (exactPacking26RInt i + exactPacking26RInt j) ^ 2 <
      (exactPacking26XInt i - exactPacking26XInt j) ^ 2 +
        (exactPacking26YInt i - exactPacking26YInt j) ^ 2 := by
  revert j
  fin_cases i <;> decide

/-- Distinct disks $i \ne j$ of the 26-disk configuration satisfy the strict integer squared
center-separation inequality $(R_i + R_j)^2 < (X_i - X_j)^2 + (Y_i - Y_j)^2$. -/
theorem exactPacking26_pairwise_lt_int :
    Pairwise (fun i j : Fin 26 ↦
      (exactPacking26RInt i + exactPacking26RInt j) ^ 2 <
        (exactPacking26XInt i - exactPacking26XInt j) ^ 2 +
          (exactPacking26YInt i - exactPacking26YInt j) ^ 2) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact sq_add_exactPacking26RInt_lt_of_lt hlt
  · exact absurd rfl hij
  · have hsym := sq_add_exactPacking26RInt_lt_of_lt hgt
    have hlhs :
        (exactPacking26RInt j + exactPacking26RInt i) ^ 2 =
          (exactPacking26RInt i + exactPacking26RInt j) ^ 2 := by
      ring
    have hrhs :
        (exactPacking26XInt j - exactPacking26XInt i) ^ 2 +
            (exactPacking26YInt j - exactPacking26YInt i) ^ 2 =
          (exactPacking26XInt i - exactPacking26XInt j) ^ 2 +
            (exactPacking26YInt i - exactPacking26YInt j) ^ 2 := by
      ring
    linarith

/-- The 26 integer radius numerators sum to
$263598308491760778318656948544348173039667679824847$. -/
theorem sum_exactPacking26RInt :
    ∑ i : Fin 26, exactPacking26RInt i =
      263598308491760778318656948544348173039667679824847 := by
  rw [Fin.sum_univ_def]
  decide

end IntegerVerification

/-! ### Certified feasibility and lower bound $L \le S_{26}$ -/

section LowerCertificate

/-- **Strict feasibility of the exact 26-disk configuration**: all 26 radii are positive and all
wall-clearance and pairwise center-separation inequalities in $[0, 1]^2$ hold strictly. -/
theorem isStrictUnitSquareDiskPacking_exactPacking26 :
    IsStrictUnitSquareDiskPacking exactPacking26Center exactPacking26Radius := by
  rw [isStrictUnitSquareDiskPacking_iff]
  set S : ℝ := (10 : ℝ) ^ 50 with hS_def
  have hS_pos : 0 < S := by positivity
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hScale : ((exactPacking26Scale : ℤ) : ℝ) = S := by
    rw [exactPacking26Scale_def, hS_def, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [exactPacking26Radius_def, exactPacking26RRat_def]
    push_cast
    rw [← hS_def]
    have hR : (0 : ℝ) < (exactPacking26RInt i : ℝ) := by
      exact_mod_cast exactPacking26RInt_pos i
    exact div_pos hR hS_pos
  · obtain ⟨hx0, hx1, hy0, hy1⟩ := exactPacking26_wall_lt_int i
    have hx0' : (exactPacking26RInt i : ℝ) < (exactPacking26XInt i : ℝ) := by
      exact_mod_cast hx0
    have hx1' : (exactPacking26RInt i : ℝ) < S - (exactPacking26XInt i : ℝ) := by
      rw [← hScale]
      exact_mod_cast hx1
    have hy0' : (exactPacking26RInt i : ℝ) < (exactPacking26YInt i : ℝ) := by
      exact_mod_cast hy0
    have hy1' : (exactPacking26RInt i : ℝ) < S - (exactPacking26YInt i : ℝ) := by
      rw [← hScale]
      exact_mod_cast hy1
    simp only [exactPacking26Center_apply_zero, exactPacking26Center_apply_one,
      exactPacking26Radius_def, exactPacking26XRat_def, exactPacking26YRat_def,
      exactPacking26RRat_def]
    push_cast
    simp only [← hS_def]
    refine ⟨div_lt_div_of_pos_right hx0' hS_pos, ?_, div_lt_div_of_pos_right hy0' hS_pos, ?_⟩
    · rw [show 1 - (exactPacking26XInt i : ℝ) / S = (S - (exactPacking26XInt i : ℝ)) / S by
        rw [sub_div, div_self hS_ne]]
      exact div_lt_div_of_pos_right hx1' hS_pos
    · rw [show 1 - (exactPacking26YInt i : ℝ) / S = (S - (exactPacking26YInt i : ℝ)) / S by
        rw [sub_div, div_self hS_ne]]
      exact div_lt_div_of_pos_right hy1' hS_pos
  · dsimp only
    simp only [exactPacking26Center_apply_zero, exactPacking26Center_apply_one,
      exactPacking26Radius_def, exactPacking26XRat_def, exactPacking26YRat_def,
      exactPacking26RRat_def]
    push_cast
    simp only [← hS_def]
    have hpair :
        ((exactPacking26RInt i : ℝ) + (exactPacking26RInt j : ℝ)) ^ 2 <
          ((exactPacking26XInt i : ℝ) - (exactPacking26XInt j : ℝ)) ^ 2 +
            ((exactPacking26YInt i : ℝ) - (exactPacking26YInt j : ℝ)) ^ 2 := by
      exact_mod_cast exactPacking26_pairwise_lt_int hij
    rw [← add_div, div_pow, ← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
    exact div_lt_div_of_pos_right hpair (sq_pos_of_pos hS_pos)

/-- **Feasibility of the exact 26-disk configuration**: the 26 disks have positive radii, lie in
$[0, 1]^2$, and have pairwise disjoint interiors. -/
theorem isUnitSquareDiskPacking_exactPacking26 :
    IsUnitSquareDiskPacking exactPacking26Center exactPacking26Radius :=
  isStrictUnitSquareDiskPacking_exactPacking26.isUnitSquareDiskPacking

/-- **Exact rational sum of radii**: the 26 rational radii sum to `lowerBound26Rat`. -/
theorem sum_exactPacking26RRat :
    ∑ i : Fin 26, exactPacking26RRat i = lowerBound26Rat := by
  simp only [exactPacking26RRat_def]
  rw [← Finset.sum_div, lowerBound26Rat_def]
  have hsum :
      (∑ i : Fin 26, (exactPacking26RInt i : ℚ)) =
        263598308491760778318656948544348173039667679824847 := by
    exact_mod_cast sum_exactPacking26RInt
  rw [hsum]

/-- **Exact real sum of radii**: the total sum of radii of the exact 26-disk configuration equals
`lowerBound26`. -/
theorem radiiSum_exactPacking26 :
    radiiSum exactPacking26Radius = lowerBound26 := by
  rw [radiiSum_apply, lowerBound26_def, ← sum_exactPacking26RRat]
  simp only [exactPacking26Radius_def, Rat.cast_sum]

/-- **Certified lower bound on $S_{26}$**: the supremum of the sum of radii of 26 variable-radius
interior-disjoint positive-radius closed disks in $[0, 1]^2$ is at least `lowerBound26`. -/
theorem lowerBound26_le_maxRadiiSum : lowerBound26 ≤ maxRadiiSum 26 := by
  rw [← radiiSum_exactPacking26]
  exact isUnitSquareDiskPacking_exactPacking26.radiiSum_le_maxRadiiSum

end LowerCertificate

end Papers.arxiv_2610_13962
