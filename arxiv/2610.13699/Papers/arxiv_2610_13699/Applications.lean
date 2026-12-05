module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13699.FirstTypeBounds
public import Papers.arxiv_2610_13699.SecondTypeBounds
public import Papers.arxiv_2610_13699.ApplicationLemmas

/-!
# Section 2.2 Applications, Theorem 1.3, Corollaries 2.1–2.4, and Remarks 4–7

This module combines the first-type bounds (`FirstTypeBounds`), the second-type bounds
(`SecondTypeBounds`), and the parameter-sign verifications (`ApplicationLemmas`) to establish
all applications in Section 1 and Section 2.2 of Yang and Tian (2026):

- **Corollary 2.1** (`corollary_2_1_gt`, `corollary_2_1_lt`) and **Theorem 1.3**
  (`theorem_1_3_gt_iff`, `theorem_1_3_lt_iff`, Barnard–Richards–Tiedeman 2010): sharp two-sided
  power-mean bounds for `Real.hypergeomMean a 1 2 x` on `a ∈ (-1, 1)`.
- **Remark 4** (`remark_4_identricMean_bounds`, `remark_4_identricMean_sharp`): the `a = 0`
  identric-mean bounds `M_{2/3}(x, 1/2) < I(1, x) < M_{\ln 2}(x, 1/2)`.
- **Lemma 2** (`lemma2_part1`, `lemma2_part3`), **Corollary 2.2** (`corollary_2_2`,
  `corollary_2_2_iff`), **Remark 5** (`remark_5_pElliptic_bounds`, `remark_5_pElliptic_iff`),
  and **Remark 6** (`remark_6_elliptic_half`, `remark_6_elliptic_complete`): sharp bounds for
  `[F(-a, a; 1; x)]^{1/a}` and complete `p`-elliptic integrals of the second kind.
- **Corollary 2.3** (`corollary_2_3`, `corollary_2_3_iff`), **Corollary 2.4**
  (`corollary_2_4`, `corollary_2_4_iff`), and **Remark 7** (`remark_7_beyond_conjecture_BRT`):
  explicit applications outside the parameter regimes of Conjecture I
  (`Real.BarnardRichardsTiedemanConjecture`).

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_13699

open Real
open PaperLib.Real (identricMean)

/-! ### 1. Corollary 2.1 and Theorem 1.3 (`(b, c) = (1, 2)`) -/

/-- Corollary 2.1, upper regime ($a \in (-1/2, 1)$): sharp two-sided power-mean bounds
$M_{(a+2)/3}(1 - x, 1/2) < \mathrm{Hm}_a(1, 2; x) < M_{p_0^\ast}(1 - x, 1/2)$ on $(0, 1)$. -/
theorem corollary_2_1_gt {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean ((a + 2) / 3) (1 - x) (1 / 2) < hypergeomMean a 1 2 x ∧
      hypergeomMean a 1 2 x < binPowerMean (hypergeomSecondOrder a 1 2) (1 - x) (1 / 2) := by
  have ha1 : a < 1 := ha.2
  have hb : (0 : ℝ) < 1 := zero_lt_one
  have hc : max (-a) 1 < (2 : ℝ) := max_lt (by linarith [ha.1]) (by norm_num)
  have hc' : max (1 : ℝ) (1 - a) < 2 := max_lt (by norm_num) (by linarith [ha.1])
  have hp0 : hypergeomFirstOrder a 2 = (a + 2) / 3 := hypergeomFirstOrder_two a
  have h1 : binPowerMean ((a + 2) / 3) (1 - x) (1 / 2) < hypergeomMean a 1 2 x := by
    have hge := first_hm_gt_pm_of_ge ha1 hb hc
      (by rw [hp0]; linarith [ha.1]) (by norm_num)
      (by rw [hp0]; intro h; linarith [h.2, ha.1]) x hx
    rwa [hp0] at hge
  have h2 : hypergeomMean a 1 2 x < binPowerMean (hypergeomSecondOrder a 1 2) (1 - x) (1 / 2) :=
    second_hm_lt_pm ha1 hb hc' (lemma1_part1_gt ha) (mem_secondUpperRegion_one_two ha) x hx
  exact ⟨h1, h2⟩

/-- Corollary 2.1, lower regime ($a \in (-1, -1/2)$): sharp two-sided power-mean bounds
$M_{p_0^\ast}(1 - x, 1/2) < \mathrm{Hm}_a(1, 2; x) < M_{(a+2)/3}(1 - x, 1/2)$ on $(0, 1)$. -/
theorem corollary_2_1_lt {a : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean (hypergeomSecondOrder a 1 2) (1 - x) (1 / 2) < hypergeomMean a 1 2 x ∧
      hypergeomMean a 1 2 x < binPowerMean ((a + 2) / 3) (1 - x) (1 / 2) := by
  have ha1 : a < 1 := by linarith [ha.2]
  have hb : (0 : ℝ) < 1 := zero_lt_one
  have hc : max (-a) 1 < (2 : ℝ) := max_lt (by linarith [ha.1]) (by norm_num)
  have hc' : max (1 : ℝ) (1 - a) < 2 := max_lt (by norm_num) (by linarith [ha.1])
  have hp0 : hypergeomFirstOrder a 2 = (a + 2) / 3 := hypergeomFirstOrder_two a
  have h1 : binPowerMean (hypergeomSecondOrder a 1 2) (1 - x) (1 / 2) < hypergeomMean a 1 2 x :=
    second_hm_gt_pm ha1 hb hc' (lemma1_part1_lt ha) (mem_secondLowerRegion_one_two ha) x hx
  have h2 : hypergeomMean a 1 2 x < binPowerMean ((a + 2) / 3) (1 - x) (1 / 2) := by
    have hlt := first_hm_lt_pm_of_le ha1 hb hc
      (by rw [hp0]; linarith [ha.2]) (by norm_num)
      (by rw [hp0]; intro h; linarith [h.2, ha.2]) x hx
    rwa [hp0] at hlt
  exact ⟨h1, h2⟩

/-- Theorem 1.3 (Barnard–Richards–Tiedeman 2010) and Corollary 2.1 sharpness for
$a \in (-1/2, 1)$: the double inequality
$M_\lambda(1 - r, 1/2) < \mathrm{Hm}_a(1, 2; r) < M_\mu(1 - r, 1/2)$ holds for all $r \in (0, 1)$
if and only if $\lambda \le (a + 2)/3$ and $\mu \ge p_0^\ast(a, 1, 2)$. -/
theorem theorem_1_3_gt_iff {a l u : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l (1 - r) (1 / 2) < hypergeomMean a 1 2 r ∧
        hypergeomMean a 1 2 r < binPowerMean u (1 - r) (1 / 2)) ↔
      l ≤ (a + 2) / 3 ∧ hypergeomSecondOrder a 1 2 ≤ u := by
  have hc' : max (1 : ℝ) (1 - a) < 2 := max_lt (by norm_num) (by linarith [ha.1])
  constructor
  · intro h
    have hl : l ≤ hypergeomFirstOrder a 2 :=
      hm_ge_pm_imp_le_firstOrder (b := 1) (c := 2) zero_lt_one (by norm_num)
        (fun r hr ↦ (h r hr).1.le)
    have hu : hypergeomSecondOrder a 1 2 ≤ u :=
      second_hm_lt_pm_sharp (b := 1) (c := 2) zero_lt_one hc'
        (fun r hr ↦ (h r hr).2.le)
    exact ⟨by rwa [hypergeomFirstOrder_two] at hl, hu⟩
  · rintro ⟨hl, hu⟩ r hr
    have hbase := corollary_2_1_gt ha hr
    have hmono := strictMono_binPowerMean_order (x := 1 - r) (w := 1 / 2)
      (by linarith [hr.2]) (by linarith [hr.1]) ⟨by norm_num, by norm_num⟩
    exact ⟨(hmono.monotone hl).trans_lt hbase.1, hbase.2.trans_le (hmono.monotone hu)⟩

/-- Theorem 1.3 (Barnard–Richards–Tiedeman 2010) and Corollary 2.1 sharpness for
$a \in (-1, -1/2)$: the double inequality
$M_\lambda(1 - r, 1/2) < \mathrm{Hm}_a(1, 2; r) < M_\mu(1 - r, 1/2)$ holds for all $r \in (0, 1)$
if and only if $\lambda \le p_0^\ast(a, 1, 2)$ and $\mu \ge (a + 2)/3$. -/
theorem theorem_1_3_lt_iff {a l u : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l (1 - r) (1 / 2) < hypergeomMean a 1 2 r ∧
        hypergeomMean a 1 2 r < binPowerMean u (1 - r) (1 / 2)) ↔
      l ≤ hypergeomSecondOrder a 1 2 ∧ (a + 2) / 3 ≤ u := by
  have hc' : max (1 : ℝ) (1 - a) < 2 := max_lt (by norm_num) (by linarith [ha.1])
  constructor
  · intro h
    have hl : l ≤ hypergeomSecondOrder a 1 2 :=
      second_hm_gt_pm_sharp (b := 1) (c := 2) zero_lt_one hc'
        (fun r hr ↦ (h r hr).1.le)
    have hu : hypergeomFirstOrder a 2 ≤ u :=
      hm_le_pm_imp_firstOrder_le (b := 1) (c := 2) zero_lt_one (by norm_num)
        (fun r hr ↦ (h r hr).2.le)
    exact ⟨hl, by rwa [hypergeomFirstOrder_two] at hu⟩
  · rintro ⟨hl, hu⟩ r hr
    have hbase := corollary_2_1_lt ha hr
    have hmono := strictMono_binPowerMean_order (x := 1 - r) (w := 1 / 2)
      (by linarith [hr.2]) (by linarith [hr.1]) ⟨by norm_num, by norm_num⟩
    exact ⟨(hmono.monotone hl).trans_lt hbase.1, hbase.2.trans_le (hmono.monotone hu)⟩

/-- Explicit nonzero-$a$ form of Theorem 1.3 for $a \in (-1/2, 1) \setminus \{0\}$, written directly
with $[F(-a, 1; 2; r)]^{1/a}$ and $(a \ln 2) / \ln(1 + a)$. -/
theorem theorem_1_3_gt_ne_zero_iff {a l u : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) (ha0 : a ≠ 0) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l (1 - r) (1 / 2) < (ordinaryHypergeometric (-a) 1 2 r) ^ (1 / a) ∧
        (ordinaryHypergeometric (-a) 1 2 r) ^ (1 / a) < binPowerMean u (1 - r) (1 / 2)) ↔
      l ≤ (a + 2) / 3 ∧ a * log 2 / log (a + 1) ≤ u := by
  have hp : hypergeomSecondOrder a 1 2 = a * log 2 / log (a + 1) := by
    rw [hypergeomSecondOrder_one_two (by linarith [ha.1]), ite_eq_right_iff]
    exact fun h ↦ absurd h ha0
  have hiff := theorem_1_3_gt_iff (l := l) (u := u) ha
  simp only [hypergeomMean_of_ne_zero ha0, hp] at hiff
  exact hiff

/-- Explicit form of Theorem 1.3 for $a \in (-1, -1/2)$, written directly with
$[F(-a, 1; 2; r)]^{1/a}$ and $(a \ln 2) / \ln(1 + a)$. -/
theorem theorem_1_3_lt_explicit_iff {a l u : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l (1 - r) (1 / 2) < (ordinaryHypergeometric (-a) 1 2 r) ^ (1 / a) ∧
        (ordinaryHypergeometric (-a) 1 2 r) ^ (1 / a) < binPowerMean u (1 - r) (1 / 2)) ↔
      l ≤ a * log 2 / log (a + 1) ∧ (a + 2) / 3 ≤ u := by
  have ha0 : a ≠ 0 := by linarith [ha.2]
  have hp : hypergeomSecondOrder a 1 2 = a * log 2 / log (a + 1) := by
    rw [hypergeomSecondOrder_one_two ha.1, ite_eq_right_iff]
    exact fun h ↦ absurd h ha0
  have hiff := theorem_1_3_lt_iff (l := l) (u := u) ha
  simp only [hypergeomMean_of_ne_zero ha0, hp] at hiff
  exact hiff

/-! ### 2. Remark 4: Identric Mean Bounds (`a = 0`) -/

/-- Remark 4: setting $a = 0$ in Corollary 2.1 gives the sharp
identric-mean bounds $M_{2/3}(x, 1/2) < I(1, x) < M_{\ln 2}(x, 1/2)$ for $x \in (0, 1)$. -/
theorem remark_4_identricMean_bounds {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean (2 / 3) x (1 / 2) < identricMean 1 x ∧
      identricMean 1 x < binPowerMean (log 2) x (1 / 2) := by
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := corollary_2_1_gt (a := 0) ⟨by norm_num, by norm_num⟩ h1x
  rw [show (0 + 2 : ℝ) / 3 = 2 / 3 by norm_num, hypergeomSecondOrder_zero_one_two,
    hypergeomMean_zero_one_two h1x, show 1 - (1 - x) = x by ring] at h
  exact h

/-- Sharpness of Remark 4: $M_\lambda(x, 1/2) < I(1, x) < M_\mu(x, 1/2)$ holds for all
$x \in (0, 1)$ if and only if $\lambda \le 2/3$ and $\mu \ge \ln 2$. -/
theorem remark_4_identricMean_sharp (l u : ℝ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l x (1 / 2) < identricMean 1 x ∧
        identricMean 1 x < binPowerMean u x (1 / 2)) ↔
      l ≤ 2 / 3 ∧ log 2 ≤ u := by
  have hiff := theorem_1_3_gt_iff (a := 0) (l := l) (u := u) ⟨by norm_num, by norm_num⟩
  rw [show (0 + 2 : ℝ) / 3 = 2 / 3 by norm_num, hypergeomSecondOrder_zero_one_two] at hiff
  rw [← hiff]
  constructor
  · intro h r hr
    have h1r : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [hypergeomMean_zero_one_two hr]
    exact h (1 - r) h1r
  · intro h x hx
    have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h' := h (1 - x) h1x
    rw [hypergeomMean_zero_one_two h1x, show 1 - (1 - x) = x by ring] at h'
    exact h'

/-! ### 3. Unconditional Lemma 2, Corollary 2.2, and Remarks 5–6 (`(b, c) = (a, 1)`) -/

/-- Lemma 2(i): for $a \in (0, 1/2]$,
$p_0(a, 1) = (a + 1)/2 < p_0^\ast(a, a, 1)$. -/
theorem lemma2_part1 {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    hypergeomFirstOrder a 1 < hypergeomSecondOrder a a 1 := by
  have hp0 : hypergeomFirstOrder a 1 = (a + 1) / 2 := hypergeomFirstOrder_one a
  exact hypergeomFirstOrder_lt_secondOrder_of_ge (by linarith [ha.2]) ha.1
    (max_lt (by linarith [ha.1]) (by linarith [ha.2])) (by linarith [ha.2])
    (by rw [hp0]; linarith [ha.2])
    (by rw [hp0]; intro h; linarith [h.2, ha.2])

/-- Lemma 2(iii): for $a \in (0, 1/2]$,
$\Delta\gamma_1(p_0^\ast) > 0$. -/
theorem lemma2_part3 {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    0 < deltaGammaOne a a 1 (hypergeomSecondOrder a a 1) := by
  have hgt := lemma2_part1 ha
  rw [hypergeomFirstOrder_one] at hgt
  exact lemma2_part3_of_gt ha hgt

/-- Parameter-region membership for Corollary 2.2: $(a, a, 1) \in \mathrm{secondUpperRegion}$
for all $a \in (0, 1/2]$. -/
theorem mem_secondUpperRegion_self_one {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (a, a, (1 : ℝ)) ∈ secondUpperRegion := by
  have hgt := lemma2_part1 ha
  rw [hypergeomFirstOrder_one] at hgt
  exact mem_secondUpperRegion_self_one_of_gt ha hgt

/-- Corollary 2.2 (`\label{C2}`, eq. `\label{F-a,a,1<>}`): for $a \in (0, 1/2]$ and
$x \in (0, 1)$,
$M_{(a+1)/2}(1 - x, a) < [F(-a, a; 1; x)]^{1/a} < M_{p_0^\ast}(1 - x, a)$,
where $p_0^\ast = -(a \ln(1 - a)) / \ln(\pi a / \sin(\pi a))$. -/
theorem corollary_2_2 {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 2)) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean ((a + 1) / 2) (1 - x) a < (ordinaryHypergeometric (-a) a 1 x) ^ (1 / a) ∧
      (ordinaryHypergeometric (-a) a 1 x) ^ (1 / a) <
        binPowerMean (-(a * log (1 - a)) / log (Real.pi * a / sin (Real.pi * a))) (1 - x) a := by
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hp0 : hypergeomFirstOrder a 1 = (a + 1) / 2 := hypergeomFirstOrder_one a
  have hp0s :
      hypergeomSecondOrder a a 1 = -(a * log (1 - a)) / log (Real.pi * a / sin (Real.pi * a)) :=
    hypergeomSecondOrder_self_one ha
  have h1 : binPowerMean ((a + 1) / 2) (1 - x) a < hypergeomMean a a 1 x := by
    have hgt := first_hm_gt_pm_of_ge (a := a) (b := a) (c := 1) (by linarith [ha.2]) ha.1
      (max_lt (by linarith [ha.1]) (by linarith [ha.2]))
      (by rw [hp0]; linarith [ha.2]) (by linarith [ha.2])
      (by rw [hp0]; intro h; linarith [h.2, ha.2]) x hx
    rwa [hp0, div_one] at hgt
  have h2 : hypergeomMean a a 1 x < binPowerMean (hypergeomSecondOrder a a 1) (1 - x) a := by
    have hlt := second_hm_lt_pm (by linarith [ha.2]) ha.1
      (max_lt (by linarith [ha.2]) (by norm_num))
      (lemma2_part1 ha) (mem_secondUpperRegion_self_one ha) x hx
    rwa [div_one] at hlt
  rw [hypergeomMean_of_ne_zero ha0] at h1 h2
  rw [hp0s] at h2
  exact ⟨h1, h2⟩

/-- Sharpness of Corollary 2.2: for $a \in (0, 1/2]$,
$M_\lambda(1 - x, a) < [F(-a, a; 1; x)]^{1/a} < M_\mu(1 - x, a)$ holds for all $x \in (0, 1)$
if and only if $\lambda \le (a + 1)/2$ and
$\mu \ge -(a \ln(1 - a)) / \ln(\pi a / \sin(\pi a))$. -/
theorem corollary_2_2_iff {a l u : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean l (1 - x) a < (ordinaryHypergeometric (-a) a 1 x) ^ (1 / a) ∧
        (ordinaryHypergeometric (-a) a 1 x) ^ (1 / a) < binPowerMean u (1 - x) a) ↔
      l ≤ (a + 1) / 2 ∧ -(a * log (1 - a)) / log (Real.pi * a / sin (Real.pi * a)) ≤ u := by
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hp0s :
      hypergeomSecondOrder a a 1 = -(a * log (1 - a)) / log (Real.pi * a / sin (Real.pi * a)) :=
    hypergeomSecondOrder_self_one ha
  constructor
  · intro h
    have hl : l ≤ hypergeomFirstOrder a 1 :=
      hm_ge_pm_imp_le_firstOrder (b := a) (c := 1) ha.1 (by linarith [ha.2])
        (fun x hx ↦ by
          rw [hypergeomMean_of_ne_zero ha0, div_one]
          exact (h x hx).1.le)
    have hu : hypergeomSecondOrder a a 1 ≤ u :=
      second_hm_lt_pm_sharp (b := a) (c := 1) ha.1
        (max_lt (by linarith [ha.2]) (by norm_num))
        (fun x hx ↦ by
          rw [hypergeomMean_of_ne_zero ha0, div_one]
          exact (h x hx).2.le)
    exact ⟨by rwa [hypergeomFirstOrder_one] at hl, by rwa [hp0s] at hu⟩
  · rintro ⟨hl, hu⟩ x hx
    have hbase := corollary_2_2 ha hx
    have hmono := strictMono_binPowerMean_order (x := 1 - x) (w := a)
      (by linarith [hx.2]) (by linarith [hx.1]) ⟨ha.1, by linarith [ha.2]⟩
    exact ⟨(hmono.monotone hl).trans_lt hbase.1, hbase.2.trans_le (hmono.monotone hu)⟩

/-- Takeuchi's generalized constant $\pi_p = \frac{2}{p} B(1/p, 1 - 1/p) =
\frac{2\pi}{p \sin(\pi / p)}$ appearing in complete $p$-elliptic integrals. -/
noncomputable def takeuchiPi (p : ℝ) : ℝ :=
  2 * Real.pi / (p * sin (Real.pi / p))

/-- Definitional equation for `takeuchiPi`. -/
theorem takeuchiPi_def : takeuchiPi = fun p : ℝ ↦ 2 * Real.pi / (p * sin (Real.pi / p)) := by rfl

/-- Pointwise evaluation of `takeuchiPi`. -/
@[simp, grind =]
theorem takeuchiPi_apply (p : ℝ) : takeuchiPi p = 2 * Real.pi / (p * sin (Real.pi / p)) := by rfl

/-- At $p = 2$, Takeuchi's constant reduces to $\pi_2 = \pi$. -/
theorem takeuchiPi_two : takeuchiPi 2 = Real.pi := by
  rw [takeuchiPi_apply, sin_pi_div_two]
  ring

/-- Positivity of $\pi_p$ for $p \ge 2$. -/
theorem takeuchiPi_pos {p : ℝ} (hp : 2 ≤ p) : 0 < takeuchiPi p := by
  rw [takeuchiPi_apply]
  have hp0 : 0 < p := by linarith
  have hsin : 0 < sin (Real.pi / p) :=
    sin_pos_of_pos_of_lt_pi (div_pos pi_pos hp0)
      (by rw [div_lt_iff₀ hp0]; nlinarith [pi_pos])
  positivity

/-- Power-scaling identity for binary power means: for $y > 0$, $w \in (0, 1)$, $p > 0$, and
any order $q \in \mathbb{R}$,
$(M_q(y^p, w))^{1/p} = M_{p q}(y, w)$. -/
theorem binPowerMean_rpow_eq {p q y w : ℝ} (hp : 0 < p) (hy : 0 < y)
    (hw0 : 0 < w) (hw1 : w < 1) :
    (binPowerMean q (y ^ p) w) ^ (1 / p) = binPowerMean (p * q) y w := by
  by_cases hq : q = 0
  · subst hq
    simp only [mul_zero, binPowerMean_zero]
    rw [← rpow_mul hy.le, ← rpow_mul hy.le]
    congr 1
    field_simp [hp.ne']
  · have hpq : p * q ≠ 0 := mul_ne_zero hp.ne' hq
    rw [binPowerMean_of_ne_zero hq, binPowerMean_of_ne_zero hpq]
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hbase : 0 < w * (y ^ p) ^ q + 1 - w := by
      have : 0 < w * (y ^ p) ^ q := by positivity
      linarith
    rw [← rpow_mul hbase.le, ← rpow_mul hy.le]
    congr 1
    field_simp [hp.ne', hq]

/-- Remark 5 (`\label{p-e2<>}`, Zhao 2023): sharp power-mean bounds for the complete
$p$-elliptic integral $\frac{\pi_p}{2} F(-1/p, 1/p; 1; 1 - (r')^p)$ for $p \ge 2$ and
$r' \in (0, 1)$, with constants $\tau_0 = (p + 1)/2$ and
$\tau_0^\ast = \ln(p / (p - 1)) / \ln(\pi_p / 2)$. -/
theorem remark_5_pElliptic_bounds {p r' : ℝ} (hp : 2 ≤ p) (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) :
    (takeuchiPi p / 2) * binPowerMean ((p + 1) / 2) r' (1 / p) <
        (takeuchiPi p / 2) * ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) ∧
      (takeuchiPi p / 2) * ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) <
        (takeuchiPi p / 2) *
          binPowerMean (log (p / (p - 1)) / log (takeuchiPi p / 2)) r' (1 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : (1 / p : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨one_div_pos.mpr hp0, one_div_le_one_div_of_le (by norm_num) hp⟩
  have hr'p_pos : 0 < r' ^ p := rpow_pos_of_pos hr'.1 p
  have hr'p_lt : r' ^ p < 1 := rpow_lt_one hr'.1.le hr'.2 hp0
  have hx : 1 - r' ^ p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc2 := corollary_2_2 ha hx
  have h1x : 1 - (1 - r' ^ p) = r' ^ p := by ring
  rw [h1x] at hc2
  have hF_pos : 0 < ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) :=
    ordinaryHypergeometric_pos_of_pos_lt (a := 1 / p) ha.1 (by linarith [ha.2])
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hF_pow :
      ((ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p)) ^ (1 / (1 / p))) ^ (1 / p) =
        ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) := by
    rw [← rpow_mul hF_pos.le]
    have hexp : 1 / (1 / p) * (1 / p) = 1 := by field_simp [hp0.ne']
    rw [hexp, rpow_one]
  have hleft_pow :
      (binPowerMean ((1 / p + 1) / 2) (r' ^ p) (1 / p)) ^ (1 / p) =
        binPowerMean ((p + 1) / 2) r' (1 / p) := by
    rw [binPowerMean_rpow_eq hp0 hr'.1 ha.1 (by linarith [ha.2])]
    congr 1; field_simp [hp0.ne']; ring
  have hright_pow :
      (binPowerMean
        (-(1 / p * log (1 - 1 / p)) / log (Real.pi * (1 / p) / sin (Real.pi * (1 / p))))
        (r' ^ p) (1 / p)) ^ (1 / p) =
        binPowerMean (log (p / (p - 1)) / log (takeuchiPi p / 2)) r' (1 / p) := by
    rw [binPowerMean_rpow_eq hp0 hr'.1 ha.1 (by linarith [ha.2])]
    congr 1
    have hlog1 : -(log (1 - 1 / p)) = log (p / (p - 1)) := by
      have h1 : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
      rw [h1, ← log_inv, inv_div]
    have harg : Real.pi * (1 / p) / sin (Real.pi * (1 / p)) = takeuchiPi p / 2 := by
      rw [takeuchiPi_apply, show Real.pi * (1 / p) = Real.pi / p by ring]
      ring
    rw [harg]
    have hnum : p * -(1 / p * log (1 - 1 / p)) = log (p / (p - 1)) := by
      rw [← hlog1]
      field_simp [hp0.ne']
    rw [mul_div_assoc', hnum]
  have hleft_pos : 0 < binPowerMean ((1 / p + 1) / 2) (r' ^ p) (1 / p) :=
    binPowerMean_pos _ hr'p_pos ha.1.le (by linarith [ha.2])
  have hF1_pos : 0 < (ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p)) ^ (1 / (1 / p)) :=
    rpow_pos_of_pos hF_pos _
  have hlt1 :
      binPowerMean ((p + 1) / 2) r' (1 / p) <
        ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) := by
    rw [← hleft_pow, ← hF_pow]
    exact rpow_lt_rpow hleft_pos.le hc2.1 (one_div_pos.mpr hp0)
  have hlt2 :
      ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) <
        binPowerMean (log (p / (p - 1)) / log (takeuchiPi p / 2)) r' (1 / p) := by
    rw [← hF_pow, ← hright_pow]
    exact rpow_lt_rpow hF1_pos.le hc2.2 (one_div_pos.mpr hp0)
  have hpi : 0 < takeuchiPi p / 2 := half_pos (takeuchiPi_pos hp)
  exact ⟨mul_lt_mul_of_pos_left hlt1 hpi, mul_lt_mul_of_pos_left hlt2 hpi⟩

/-- Sharpness of Remark 5: for $p \ge 2$, the bounds
$\frac{\pi_p}{2} M_\lambda(r', 1/p) < \frac{\pi_p}{2} F(-1/p, 1/p; 1; 1 - (r')^p) <
\frac{\pi_p}{2} M_\mu(r', 1/p)$ hold for all $r' \in (0, 1)$ if and only if
$\lambda \le (p + 1)/2$ and $\mu \ge \ln(p / (p - 1)) / \ln(\pi_p / 2)$. -/
theorem remark_5_pElliptic_iff {p l u : ℝ} (hp : 2 ≤ p) :
    (∀ r' ∈ Set.Ioo (0 : ℝ) 1,
      (takeuchiPi p / 2) * binPowerMean l r' (1 / p) <
          (takeuchiPi p / 2) * ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) ∧
        (takeuchiPi p / 2) * ordinaryHypergeometric (-(1 / p)) (1 / p) 1 (1 - r' ^ p) <
          (takeuchiPi p / 2) * binPowerMean u r' (1 / p)) ↔
      l ≤ (p + 1) / 2 ∧ log (p / (p - 1)) / log (takeuchiPi p / 2) ≤ u := by
  have hp0 : 0 < p := by linarith
  have hpi : 0 < takeuchiPi p / 2 := half_pos (takeuchiPi_pos hp)
  have ha : (1 / p : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨one_div_pos.mpr hp0, one_div_le_one_div_of_le (by norm_num) hp⟩
  constructor
  · intro h
    have hiff := (corollary_2_2_iff (l := l / p) (u := u / p) ha).mp
    have hinner :
        ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          binPowerMean (l / p) (1 - x) (1 / p) <
              (ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x) ^ (1 / (1 / p)) ∧
            (ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x) ^ (1 / (1 / p)) <
              binPowerMean (u / p) (1 - x) (1 / p) := by
      intro x hx
      set r' : ℝ := (1 - x) ^ (1 / p) with hr'_def
      have hr' : r' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨rpow_pos_of_pos (by linarith [hx.2]) _,
          rpow_lt_one (by linarith [hx.2]) (by linarith [hx.1]) (one_div_pos.mpr hp0)⟩
      have hr'p : r' ^ p = 1 - x := by
        rw [hr'_def, ← rpow_mul (by linarith [hx.2]), one_div_mul_cancel hp0.ne', rpow_one]
      have h' := h r' hr'
      rw [show 1 - r' ^ p = x by linarith] at h'
      have h1 : binPowerMean l r' (1 / p) < ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x :=
        lt_of_mul_lt_mul_left h'.1 hpi.le
      have h2 : ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x < binPowerMean u r' (1 / p) :=
        lt_of_mul_lt_mul_left h'.2 hpi.le
      have hpm_l : (binPowerMean (l / p) (1 - x) (1 / p)) ^ (1 / p) =
          binPowerMean l r' (1 / p) := by
        rw [← hr'p, binPowerMean_rpow_eq hp0 hr'.1 ha.1 (by linarith [ha.2]),
          mul_div_cancel₀ l hp0.ne']
      have hpm_u : (binPowerMean (u / p) (1 - x) (1 / p)) ^ (1 / p) =
          binPowerMean u r' (1 / p) := by
        rw [← hr'p, binPowerMean_rpow_eq hp0 hr'.1 ha.1 (by linarith [ha.2]),
          mul_div_cancel₀ u hp0.ne']
      have hF_pos : 0 < ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x :=
        ordinaryHypergeometric_pos_of_pos_lt (a := 1 / p) ha.1 (by linarith [ha.2])
          (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
      have h1_pos : 0 < binPowerMean (l / p) (1 - x) (1 / p) :=
        binPowerMean_pos _ (by linarith [hx.2]) ha.1.le (by linarith [ha.2])
      have h2_pos : 0 < binPowerMean (u / p) (1 - x) (1 / p) :=
        binPowerMean_pos _ (by linarith [hx.2]) ha.1.le (by linarith [ha.2])
      have hpow_l :
          binPowerMean (l / p) (1 - x) (1 / p) <
            (ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x) ^ (1 / (1 / p)) := by
        have hstep := rpow_lt_rpow (by rw [← hpm_l]; exact rpow_nonneg h1_pos.le _) h1 hp0
        rw [← hpm_l, ← rpow_mul h1_pos.le, one_div_mul_cancel hp0.ne', rpow_one] at hstep
        simpa [one_div_one_div] using hstep
      have hpow_u :
          (ordinaryHypergeometric (-(1 / p)) (1 / p) 1 x) ^ (1 / (1 / p)) <
            binPowerMean (u / p) (1 - x) (1 / p) := by
        have hstep := rpow_lt_rpow hF_pos.le h2 hp0
        rw [← hpm_u, ← rpow_mul h2_pos.le, one_div_mul_cancel hp0.ne', rpow_one] at hstep
        simpa [one_div_one_div] using hstep
      exact ⟨hpow_l, hpow_u⟩
    obtain ⟨hl, hu⟩ := hiff hinner
    have hl' : l ≤ (p + 1) / 2 := by
      rw [div_le_iff₀ hp0] at hl
      have hrhs : (1 / p + 1) / 2 * p = (p + 1) / 2 := by field_simp [hp0.ne']; ring
      linarith
    have hu' : log (p / (p - 1)) / log (takeuchiPi p / 2) ≤ u := by
      rw [le_div_iff₀ hp0] at hu
      have hlog1 : -(log (1 - 1 / p)) = log (p / (p - 1)) := by
        have h1 : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
        rw [h1, ← log_inv, inv_div]
      have harg : Real.pi * (1 / p) / sin (Real.pi * (1 / p)) = takeuchiPi p / 2 := by
        rw [takeuchiPi_apply, show Real.pi * (1 / p) = Real.pi / p by ring]; ring
      have hlhs :
          -(1 / p * log (1 - 1 / p)) / log (Real.pi * (1 / p) / sin (Real.pi * (1 / p))) * p =
            log (p / (p - 1)) / log (takeuchiPi p / 2) := by
        rw [harg, div_mul_eq_mul_div, ← hlog1]
        congr 1; field_simp [hp0.ne']
      linarith
    exact ⟨hl', hu'⟩
  · rintro ⟨hl, hu⟩ r' hr'
    have hbase := remark_5_pElliptic_bounds hp hr'
    have hmono := strictMono_binPowerMean_order (x := r') (w := 1 / p)
      hr'.1 hr'.2.ne ⟨ha.1, by linarith [ha.2]⟩
    exact ⟨(mul_le_mul_of_nonneg_left (hmono.monotone hl) hpi.le).trans_lt hbase.1,
      hbase.2.trans_le (mul_le_mul_of_nonneg_left (hmono.monotone hu) hpi.le)⟩

/-- Remark 6 (first form): setting $a = 1/2$ in Corollary 2.2 gives
$M_{3/4}(1 - x, 1/2) < [F(-1/2, 1/2; 1; x)]^2 < M_{\ln 2 / (2 \ln(\pi/2))}(1 - x, 1/2)$
on $(0, 1)$, with sharp constants. -/
theorem remark_6_elliptic_half {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean (3 / 4) (1 - x) (1 / 2) <
        (ordinaryHypergeometric (-1 / 2 : ℝ) (1 / 2) 1 x) ^ 2 ∧
      (ordinaryHypergeometric (-1 / 2 : ℝ) (1 / 2) 1 x) ^ 2 <
        binPowerMean (log 2 / (2 * log (Real.pi / 2))) (1 - x) (1 / 2) := by
  have hc2 := corollary_2_2 (a := 1 / 2) ⟨by norm_num, le_rfl⟩ hx
  have h1 : (1 / 2 + 1 : ℝ) / 2 = 3 / 4 := by norm_num
  have h2 :
      -((1 / 2 : ℝ) * log (1 - 1 / 2)) / log (Real.pi * (1 / 2) / sin (Real.pi * (1 / 2))) =
        log 2 / (2 * log (Real.pi / 2)) := by
    have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [hpi2, sin_pi_div_two, div_one, show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, log_inv]
    ring
  have h3 : -(1 / 2 : ℝ) = -1 / 2 := by ring
  have h4 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [h1, h2, h3, h4, rpow_two] at hc2
  exact hc2

/-- Remark 6 (complete elliptic integral form): for $r' \in (0, 1)$,
$M_{3/2}(r', 1/2) < F(-1/2, 1/2; 1; 1 - (r')^2) < M_{\ln 2 / \ln(\pi/2)}(r', 1/2)$,
with sharp constants (equivalently for $\frac{2}{\pi} E(r)$ with $r' = \sqrt{1 - r^2}$). -/
theorem remark_6_elliptic_complete {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean (3 / 2) r' (1 / 2) <
        ordinaryHypergeometric (-1 / 2 : ℝ) (1 / 2) 1 (1 - r' ^ 2) ∧
      ordinaryHypergeometric (-1 / 2 : ℝ) (1 / 2) 1 (1 - r' ^ 2) <
        binPowerMean (log 2 / log (Real.pi / 2)) r' (1 / 2) := by
  have h := remark_5_pElliptic_bounds (p := 2) le_rfl hr'
  have hpi : 0 < takeuchiPi 2 / 2 := half_pos (takeuchiPi_pos le_rfl)
  have h1 := lt_of_mul_lt_mul_left h.1 hpi.le
  have h2 := lt_of_mul_lt_mul_left h.2 hpi.le
  rw [show (2 + 1 : ℝ) / 2 = 3 / 2 by norm_num, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    rpow_two] at h1
  rw [takeuchiPi_two, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show -(1 / 2 : ℝ) = -1 / 2 by ring, rpow_two] at h2
  exact ⟨h1, h2⟩

/-! ### 4. Corollaries 2.3 and 2.4, and Remark 7 -/

/-- Corollary 2.3: for $x \in (0, 1)$,
$[F(3/2, 1/2; 3; x)]^{-2/3} < M_{p_0^\ast}(1 - x, 1/6)$, where
$p_0^\ast = \frac{3 \ln(6/5)}{2 \ln(16/(3\pi))}$. -/
theorem corollary_2_3 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (ordinaryHypergeometric (3 / 2 : ℝ) (1 / 2) 3 x) ^ (-2 / 3 : ℝ) <
      binPowerMean (3 * log (6 / 5) / (2 * log (16 / (3 * Real.pi)))) (1 - x) (1 / 6) := by
  have hlt := second_hm_lt_pm (a := -3 / 2) (b := 1 / 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num)
    hypergeomFirstOrder_lt_secondOrder_cor3 mem_secondUpperRegion_cor3 x hx
  rw [hypergeomMean_of_ne_zero (by norm_num), hypergeomSecondOrder_cor3,
    show -(-3 / 2 : ℝ) = 3 / 2 by norm_num, show (1 : ℝ) / (-3 / 2) = -2 / 3 by norm_num,
    show (1 / 2 : ℝ) / 3 = 1 / 6 by norm_num] at hlt
  exact hlt

/-- Sharpness of Corollary 2.3: $[F(3/2, 1/2; 3; x)]^{-2/3} < M_p(1 - x, 1/6)$ holds for all
$x \in (0, 1)$ if and only if $p \ge \frac{3 \ln(6/5)}{2 \ln(16/(3\pi))}$. -/
theorem corollary_2_3_iff (p : ℝ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (ordinaryHypergeometric (3 / 2 : ℝ) (1 / 2) 3 x) ^ (-2 / 3 : ℝ) <
        binPowerMean p (1 - x) (1 / 6)) ↔
      3 * log (6 / 5) / (2 * log (16 / (3 * Real.pi))) ≤ p := by
  have hiff := second_hm_lt_pm_iff (a := -3 / 2) (b := 1 / 2) (c := 3) (p := p)
    (by norm_num) (by norm_num) (by norm_num)
    hypergeomFirstOrder_lt_secondOrder_cor3 mem_secondUpperRegion_cor3
  simp only [hypergeomMean_of_ne_zero (by norm_num : (-3 / 2 : ℝ) ≠ 0), hypergeomSecondOrder_cor3,
    show -(-3 / 2 : ℝ) = 3 / 2 by norm_num, show (1 : ℝ) / (-3 / 2) = -2 / 3 by norm_num,
    show (1 / 2 : ℝ) / 3 = 1 / 6 by norm_num] at hiff
  exact hiff

/-- Corollary 2.4: for $x \in (0, 1)$,
$M_{p_0^\ast}(1 - x, 3/4) < [F(1/2, 9/4; 3; x)]^{-2}$, where
$p_0^\ast = \ln 2 / \ln\!\left(\frac{\Gamma(3)\Gamma(1/4)}{\Gamma(5/2)\Gamma(3/4)}\right)$. -/
theorem corollary_2_4 {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    binPowerMean (log 2 / log (Gamma 3 * Gamma (1 / 4) / (Gamma (5 / 2) * Gamma (3 / 4))))
        (1 - x) (3 / 4) <
      (ordinaryHypergeometric (1 / 2 : ℝ) (9 / 4) 3 x) ^ (-2 : ℝ) := by
  have hgt := second_hm_gt_pm (a := -1 / 2) (b := 9 / 4) (c := 3)
    (by norm_num) (by norm_num) (by norm_num)
    hypergeomSecondOrder_lt_firstOrder_cor4 mem_secondLowerRegion_cor4 x hx
  rw [hypergeomMean_of_ne_zero (by norm_num), hypergeomSecondOrder_cor4,
    show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 : ℝ) / (-1 / 2) = -2 by norm_num,
    show (9 / 4 : ℝ) / 3 = 3 / 4 by norm_num] at hgt
  exact hgt

/-- Sharpness of Corollary 2.4: $M_p(1 - x, 3/4) < [F(1/2, 9/4; 3; x)]^{-2}$ holds for all
$x \in (0, 1)$ if and only if
$p \le \ln 2 / \ln\!\left(\frac{\Gamma(3)\Gamma(1/4)}{\Gamma(5/2)\Gamma(3/4)}\right)$. -/
theorem corollary_2_4_iff (p : ℝ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      binPowerMean p (1 - x) (3 / 4) <
        (ordinaryHypergeometric (1 / 2 : ℝ) (9 / 4) 3 x) ^ (-2 : ℝ)) ↔
      p ≤ log 2 / log (Gamma 3 * Gamma (1 / 4) / (Gamma (5 / 2) * Gamma (3 / 4))) := by
  have hiff := second_hm_gt_pm_iff (a := -1 / 2) (b := 9 / 4) (c := 3) (p := p)
    (by norm_num) (by norm_num) (by norm_num)
    hypergeomSecondOrder_lt_firstOrder_cor4 mem_secondLowerRegion_cor4
  simp only [hypergeomMean_of_ne_zero (by norm_num : (-1 / 2 : ℝ) ≠ 0), hypergeomSecondOrder_cor4,
    show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 : ℝ) / (-1 / 2) = -2 by norm_num,
    show (9 / 4 : ℝ) / 3 = 3 / 4 by norm_num] at hiff
  exact hiff

/-- Remark 7: both parameter triples $(-3/2, 1/2, 3)$ and $(-1/2, 9/4, 3)$
satisfy $\min(2b, 1 - 2a) < c < \max(2b, 1 - 2a)$, placing them strictly outside both hypothesis
regimes of Conjecture I (`Real.BarnardRichardsTiedemanConjecture`), while Corollaries 2.3 and 2.4
nonetheless establish sharp second-type power-mean bounds. -/
theorem remark_7_beyond_conjecture_BRT :
    (min (2 * (1 / 2 : ℝ)) (1 - 2 * (-3 / 2 : ℝ)) < 3 ∧
      (3 : ℝ) < max (2 * (1 / 2 : ℝ)) (1 - 2 * (-3 / 2 : ℝ))) ∧
    (min (2 * (9 / 4 : ℝ)) (1 - 2 * (-1 / 2 : ℝ)) < 3 ∧
      (3 : ℝ) < max (2 * (9 / 4 : ℝ)) (1 - 2 * (-1 / 2 : ℝ))) :=
  ⟨remark7_strict_between_cor3, remark7_strict_between_cor4⟩

end Papers.arxiv_2610_13699

end
