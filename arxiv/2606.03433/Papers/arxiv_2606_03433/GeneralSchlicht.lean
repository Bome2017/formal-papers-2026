module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski,
   "First-order Schwartian derivative and some classes of univalent functions",
   arXiv:2606.03433, https://arxiv.org/abs/2606.03433. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03433.Defs
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.NumberTheory.ModularForms.FaberPolynomial

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 3: Estimate of $|S'_{f}(0)|$ for the General Class $\mathcal{S}$

Formalizes Section 3 of Milutin Obradović and Nikola Tuneski, *First-order Schwartian derivative
and some classes of univalent functions* (`arXiv:2606.03433v1`), proved under standard Lean
axioms:

- Constructs the canonical odd square-root transform $f_2(z) = \sqrt{f(z^2)} \in \mathcal{S}$
  (`oddSqrtLift`, Equation (13)), its exterior Laurent coefficients $c_n$ (`oddInvLaurentCoeff`),
  and its symmetric Grunsky coefficients $\omega_{p,q}$ (`oddGrunskyCoeff`) built via Faber
  polynomials (`Polynomial.grunskyCoeff`).
- Establishes the exterior schlicht expansion of $\zeta \mapsto (f_2(\zeta^{-1}))^{-1}$ and
  deduces the first-row Grunsky inequality (Equation (16)):
  $$|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 \le 1.$$
- Proves all four of Lebedev's coefficient relations (Equation (17)) expressing $a_2, a_3, a_4$
  and the cubic relation among $\omega_{11}, \omega_{13}, \omega_{15}, \omega_{33}$, together with
  the identities
  $$S'_f(0) = 48\left(\omega_{33} - \frac{1}{3}\omega_{11}^3\right)
    = 48(\omega_{15} - \omega_{11}\omega_{13}).$$
- Analyzes the auxiliary function $g(x, y) = \frac{1}{\sqrt{5}}\sqrt{1 - x^2 - 3 y^2} + x y$ on
  $\Omega = \{(x, y) : 0 \le x \le 1,\; 0 \le y \le \frac{1}{\sqrt{3}}\sqrt{1 - x^2}\}$
  (`grunskyAuxG`, `grunskyDomainOmega`), proving its boundary estimates, critical-point evaluation
  at $(1/\sqrt{5}, 1/\sqrt{15})$, and global maximum $4\sqrt{3}/15$, culminating in **Theorem 5**:
  $$|S'_f(0)| \le \frac{64}{5}\sqrt{3} \quad (f \in \mathcal{S}).$$
-/

public section

namespace Papers.arxiv_2606_03433

open Complex Filter Metric Set Topology

/-! ### 1. Odd square-root transform and Grunsky coefficients -/

/-- Canonical odd square-root transform $f_2(z) = \sqrt{f(z^2)} \in \mathcal{S}$ of a univalent
function $f \in \mathcal{S}$ (Equation (13)). Defaults to `id` outside $\mathcal{S}$. -/
noncomputable def oddSqrtLift (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hf : IsSchlicht f then (exists_odd_isSchlicht_sq_eq hf).choose else id

/-- Definitional unfolding of `oddSqrtLift` on $\mathcal{S}$. -/
theorem oddSqrtLift_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    oddSqrtLift f = (exists_odd_isSchlicht_sq_eq hf).choose := by
  classical
  simp only [oddSqrtLift, hf, ↓reduceDIte]

/-- For $f \in \mathcal{S}$, the odd square-root transform $f_2 = \mathrm{oddSqrtLift}\, f$
belongs to $\mathcal{S}$. -/
theorem oddSqrtLift_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsSchlicht (oddSqrtLift f) := by
  rw [oddSqrtLift_of_isSchlicht hf]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.1

/-- For $f \in \mathcal{S}$, $f_2 = \mathrm{oddSqrtLift}\, f$ is odd on the unit disc. -/
theorem oddSqrtLift_neg {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    oddSqrtLift f (-z) = -oddSqrtLift f z := by
  rw [oddSqrtLift_of_isSchlicht hf]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.1 z hz

/-- For $f \in \mathcal{S}$, $f_2(z)^2 = f(z^2)$ on the unit disc. -/
theorem oddSqrtLift_sq {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    oddSqrtLift f z ^ 2 = f (z ^ 2) := by
  rw [oddSqrtLift_of_isSchlicht hf]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.2.1 z hz

/-- Uniqueness of the normalized holomorphic square-root lift on the unit disc. -/
theorem oddSqrtLift_eqOn {f h' : ℂ → ℂ} (hf : IsSchlicht f)
    (hh'd : DifferentiableOn ℂ h' (Metric.ball 0 1)) (hdh'0 : deriv h' 0 = 1)
    (hh'sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h' z ^ 2 = f (z ^ 2)) :
    Set.EqOn h' (oddSqrtLift f) (Metric.ball 0 1) := by
  rw [oddSqrtLift_of_isSchlicht hf]
  exact (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.2.2.1 h' hh'd hdh'0 hh'sq

/-- Exterior Laurent coefficients $c_n$ ($n \ge 0$) in the expansion
$1 / f_2(z) = z^{-1} + \sum_{n=0}^\infty c_n z^n$ on $B(0, 1) \setminus \{0\}$, where
$f_2 = \mathrm{oddSqrtLift}\, f$. -/
noncomputable def oddInvLaurentCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  taylorCoeffZero (fun z ↦ (dslope (oddSqrtLift f) 0 z)⁻¹) (n + 1)

/-- Definitional unfolding of `oddInvLaurentCoeff`. -/
theorem oddInvLaurentCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    oddInvLaurentCoeff f n =
      taylorCoeffZero (fun z ↦ (dslope (oddSqrtLift f) 0 z)⁻¹) (n + 1) := by
  rw [oddInvLaurentCoeff]

/-- Grunsky coefficients $\omega_{p,q}$ ($p, q \ge 1$) of the odd square-root transform
$f_2(z) = \sqrt{f(z^2)}$, defined from the exterior Laurent coefficients $c_n$ via Faber
polynomials as $\omega_{p,q} = -g_{p,q} / p$ where
$g_{p,q} = \mathrm{Polynomial.grunskyCoeff}\, c\, p\, q$. -/
noncomputable def oddGrunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  -(Polynomial.grunskyCoeff (oddInvLaurentCoeff f) p q) / (p : ℂ)

/-- Definitional unfolding of `oddGrunskyCoeff`. -/
theorem oddGrunskyCoeff_def (f : ℂ → ℂ) (p q : ℕ) :
    oddGrunskyCoeff f p q =
      -(Polynomial.grunskyCoeff (oddInvLaurentCoeff f) p q) / (p : ℂ) := by
  rw [oddGrunskyCoeff]

/-- Symmetry of the Grunsky coefficients: $\omega_{p,q} = \omega_{q,p}$ for all $p, q \ge 1$. -/
theorem oddGrunskyCoeff_symm {f : ℂ → ℂ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    oddGrunskyCoeff f p q = oddGrunskyCoeff f q p := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomm := Polynomial.mul_grunskyCoeff_comm (oddInvLaurentCoeff f) hp hq
  simp only [oddGrunskyCoeff_def]
  field_simp [hp0, hq0]
  linear_combination -hcomm

/-- First-row Grunsky coefficients equal the negated exterior Laurent coefficients:
$\omega_{1, q} = -c_q$ for all $q \ge 1$. -/
theorem oddGrunskyCoeff_one_left (f : ℂ → ℂ) {q : ℕ} (hq : 1 ≤ q) :
    oddGrunskyCoeff f 1 q = -oddInvLaurentCoeff f q := by
  simp only [oddGrunskyCoeff_def, Polynomial.grunskyCoeff_def, Polynomial.faberPoly_one,
    Nat.cast_one, div_one]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, HahnSeries.coeff_sub,
    LaurentSeries.coeff_simplePoleLaurent_natCast, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne (by omega : (q : ℤ) ≠ 0), sub_zero]

/-! ### 2. Analytic helpers for Taylor series on the unit disc -/

private lemma dslope_zero_ne_zero_of_schlicht {h : ℂ → ℂ} (hh : IsSchlicht h) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope h 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [dslope_same, hh.deriv_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field, hh.map_zero, sub_zero, sub_zero]
    refine div_ne_zero (fun h0 ↦ hz0 ?_) hz0
    exact hh.injOn hz (mem_ball_self one_pos) (h0.trans hh.map_zero.symm)

private lemma differentiableOn_inv_dslope_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ (fun z ↦ (dslope (oddSqrtLift f) 0 z)⁻¹) (Metric.ball 0 1) := by
  have hh := oddSqrtLift_isSchlicht hf
  have hds : DifferentiableOn ℂ (dslope (oddSqrtLift f) 0) (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hh.differentiableOn
  exact hds.inv fun z hz ↦ dslope_zero_ne_zero_of_schlicht hh hz

private lemma inv_dslope_oddSqrtLift_even {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope (oddSqrtLift f) 0 (-z))⁻¹ = (dslope (oddSqrtLift f) 0 z)⁻¹ := by
  have hh := oddSqrtLift_isSchlicht hf
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz0
    rw [dslope_of_ne _ hnz, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
      hh.map_zero, sub_zero, sub_zero, sub_zero, sub_zero, oddSqrtLift_neg hf hz, neg_div_neg_eq]

private lemma taylorCoeffZero_odd_eq_zero_of_even {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (heven : ∀ z ∈ Metric.ball (0 : ℂ) 1, q (-z) = q z) {n : ℕ} (hn : Odd n) :
    taylorCoeffZero q n = 0 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * taylorCoeffZero q k) * z ^ k) (q z) := by
    intro z hz
    have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hs := hasSum_taylorCoeffZero_mul_pow hq hnz
    rw [heven z hz] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have heq := taylorCoeffZero_eq_of_hasSum_on_ball hsum n
  rw [Odd.neg_one_pow hn] at heq
  linear_combination heq / 2

/-- Even-indexed exterior Laurent coefficients of $1 / f_2(z)$ vanish: $c_{2k} = 0$. -/
theorem oddInvLaurentCoeff_even_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f) {n : ℕ} (hn : Even n) :
    oddInvLaurentCoeff f n = 0 := by
  rw [oddInvLaurentCoeff_def]
  exact taylorCoeffZero_odd_eq_zero_of_even (differentiableOn_inv_dslope_oddSqrtLift hf)
    (fun z hz ↦ inv_dslope_oddSqrtLift_even hf hz) (hn.add_one)

private lemma taylorCoeffZero_mul {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ g z * h z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero g k * taylorCoeffZero h (n - k) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_an : AnalyticAt ℂ g 0 := hg.analyticAt (isOpen_ball.mem_nhds h0)
  have hh_an : AnalyticAt ℂ h 0 := hh.analyticAt (isOpen_ball.mem_nhds h0)
  have hg_c : ContDiffAt ℂ n g 0 := hg_an.contDiffAt.of_le le_top
  have hh_c : ContDiffAt ℂ n h 0 := hh_an.contDiffAt.of_le le_top
  rw [taylorCoeffZero_def]
  change iteratedDeriv n (g * h) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul hg_c hh_c, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hkn
  have hchoose_c : ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) =
      (n.factorial : ℂ) := by exact_mod_cast hchoose
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← hchoose_c]
  field_simp [hk_ne, hnk_ne, hn_ne, hch_ne]

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := by
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffZero f (m + 1) * w ^ m) (dslope f 0 w) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [dslope_same, hf.deriv_zero]
      have h1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
      have hsingle : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
      refine hsingle.congr_fun fun m ↦ ?_
      cases m with
      | zero => simp [h1]
      | succ m => simp
    · have hs := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hw
      have h0 : taylorCoeffZero f 0 = 0 := by rw [taylorCoeffZero_zero, hf.map_zero]
      have hshift : HasSum (fun m : ℕ ↦ taylorCoeffZero f (m + 1) * w ^ (m + 1)) (f w) := by
        simpa [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr hs
      have hdiv := hshift.div_const w
      rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
      refine hdiv.congr_fun fun m ↦ ?_
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hw0]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma taylorCoeffZero_comp_sq {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ d (z ^ 2)) n =
      if Even n then taylorCoeffZero d (n / 2) else 0 := by
  let b : ℕ → ℂ := fun m ↦ if Even m then taylorCoeffZero d (m / 2) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ b m * z ^ m) (d (z ^ 2)) := by
    intro z hz
    have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    have hs := hasSum_taylorCoeffZero_mul_pow hd hz2
    refine (Function.Injective.hasSum_iff (f := fun m : ℕ ↦ b m * z ^ m)
      (g := fun k : ℕ ↦ 2 * k) (fun a b h ↦ by dsimp at h; omega) ?_).mp ?_
    · intro m hm
      have hnot : ¬ Even m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, by dsimp; omega⟩
      simp [b, hnot]
    · refine hs.congr_fun fun k ↦ ?_
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hdiv : (2 * k) / 2 = k := by omega
      simp [b, hev, hdiv, pow_mul]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-! ### 3. Exterior schlicht expansion and first-row Grunsky inequality (Equation (16)) -/

/-- For $f \in \mathcal{S}$, the exterior inversion $g(\zeta) = (f_2(\zeta^{-1}))^{-1}$ of the
odd square-root transform $f_2 = \mathrm{oddSqrtLift}\, f$ satisfies
`Complex.HasExteriorSchlichtExpansion g 0 (fun n ↦ -oddGrunskyCoeff f 1 n)`. -/
theorem hasExteriorSchlichtExpansion_oddSqrtLift {f : ℂ → ℂ} (hf : IsSchlicht f) :
    HasExteriorSchlichtExpansion (fun ζ ↦ (oddSqrtLift f ζ⁻¹)⁻¹) 0
      (fun n ↦ -oddGrunskyCoeff f 1 n) := by
  have hh := oddSqrtLift_isSchlicht hf
  obtain ⟨b, hb, _⟩ := (exists_odd_isSchlicht_sq_eq hf).choose_spec.2.2.2.2
  rw [← oddSqrtLift_of_isSchlicht hf] at hb
  rcases hasExteriorSchlichtExpansion_iff.mp hb with ⟨hg_diff, hg_inj, _⟩
  have hq_diff := differentiableOn_inv_dslope_oddSqrtLift hf
  refine hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, fun ζ hζ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hinv_mem : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
  set q : ℂ → ℂ := fun z ↦ (dslope (oddSqrtLift f) 0 z)⁻¹
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]
    simp [q, dslope_same, hh.deriv_zero]
  have hq1 : taylorCoeffZero q 1 = 0 := by
    have h0 := oddInvLaurentCoeff_even_eq_zero hf (⟨0, rfl⟩ : Even 0)
    rwa [oddInvLaurentCoeff_def] at h0
  have hs := hasSum_taylorCoeffZero_mul_pow hq_diff hinv_mem
  have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero q (n + 2) * (ζ⁻¹) ^ (n + 2))
      (q ζ⁻¹ - 1) := by
    simpa [Finset.sum_range_succ, hq0, hq1] using (hasSum_nat_add_iff' 2).mpr hs
  have hg_eq : (oddSqrtLift f ζ⁻¹)⁻¹ - ζ - 0 = ζ * (q ζ⁻¹ - 1) := by
    have hds_ne : dslope (oddSqrtLift f) 0 ζ⁻¹ ≠ 0 :=
      dslope_zero_ne_zero_of_schlicht hh hinv_mem
    have hhz_ne : oddSqrtLift f ζ⁻¹ ≠ 0 := by
      intro h0
      apply hds_ne
      rw [dslope_of_ne _ hinv_ne, slope_def_field, hh.map_zero, h0, sub_zero, zero_div]
    dsimp [q]
    rw [dslope_of_ne _ hinv_ne, slope_def_field, hh.map_zero, sub_zero, sub_zero]
    field_simp [hζ0, hhz_ne]
    ring
  rw [hg_eq]
  refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
  have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
    field_simp [hζ0]
  rw [oddGrunskyCoeff_one_left f (Nat.succ_pos n), neg_neg, oddInvLaurentCoeff_def, ← hexp]
  ring

/-- **Equation (16)** (`\label{eq-16}`, lines 422–425): first-row Grunsky inequality for the
odd square-root transform $f_2$ of $f \in \mathcal{S}$,
$$|\omega_{11}|^2 + 3|\omega_{13}|^2 + 5|\omega_{15}|^2 \le 1.$$ -/
theorem grunsky_first_row_ineq {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖oddGrunskyCoeff f 1 1‖ ^ 2 + 3 * ‖oddGrunskyCoeff f 1 3‖ ^ 2 +
      5 * ‖oddGrunskyCoeff f 1 5‖ ^ 2 ≤ 1 := by
  have hexp := hasExteriorSchlichtExpansion_oddSqrtLift hf
  have hsum := summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hexp
  have hle := tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hexp
  have hfin := hsum.sum_le_tsum ({0, 2, 4} : Finset ℕ) (fun n _ ↦ by positivity)
  have hbound : ∑ n ∈ ({0, 2, 4} : Finset ℕ),
      ((n + 1 : ℕ) : ℝ) * ‖-oddGrunskyCoeff f 1 (n + 1)‖ ^ 2 ≤ 1 := hfin.trans hle
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, norm_neg] at hbound
  norm_num at hbound
  linarith

/-! ### 4. Lebedev's coefficient relations (Equation (17)) and $S'_f(0)$ -/

private lemma faberPoly_three_of_even_zero {c : ℕ → ℂ} (hc0 : c 0 = 0) (hc2 : c 2 = 0) :
    Polynomial.faberPoly c 3 = Polynomial.X ^ 3 - Polynomial.C (3 * c 1) * Polynomial.X := by
  have h1 : Polynomial.faberPoly c 1 = Polynomial.X := by
    rw [Polynomial.faberPoly_one, hc0, map_zero, sub_zero]
  have h2 : Polynomial.faberPoly c 2 = Polynomial.X ^ 2 - Polynomial.C (2 * c 1) := by
    rw [Polynomial.faberPoly_succ_succ c 0, hc0, map_zero, sub_zero, h1]
    simp [sq]
  rw [Polynomial.faberPoly_succ_succ c 1, hc0, hc2, map_zero, sub_zero, h2]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := rfl
  rw [hIcc, Finset.sum_singleton]
  simp only [show 1 + 1 - 1 = 1 by rfl, h1, mul_zero, map_zero, sub_zero]
  rw [show (3 : ℂ) * c 1 = 2 * c 1 + c 1 by ring, map_add]
  ring

private lemma grunskyCoeff_three_three_of_even_zero {c : ℕ → ℂ} (hc0 : c 0 = 0) (hc2 : c 2 = 0) :
    Polynomial.grunskyCoeff c 3 3 = 3 * c 5 + 3 * c 1 * c 3 + c 1 ^ 3 := by
  rw [Polynomial.grunskyCoeff_def, faberPoly_three_of_even_zero hc0 hc2]
  set S : LaurentSeries ℂ := LaurentSeries.simplePoleLaurent c
  set u : LaurentSeries ℂ := HahnSeries.single (-1 : ℤ) (1 : ℂ)
  set P : PowerSeries ℂ := PowerSeries.mk c
  have hP : ∀ k : ℕ, PowerSeries.coeff k P = c k := fun k ↦ PowerSeries.coeff_mk k c
  have hS : S = u + (P : LaurentSeries ℂ) := LaurentSeries.simplePoleLaurent_def c
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, HahnSeries.coeff_sub]
  have hlin : (HahnSeries.C (3 * c 1) * S).coeff (3 : ℤ) = 3 * c 1 * c 3 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    dsimp [S]
    simpa using congrArg (3 * c 1 * ·) (LaurentSeries.coeff_simplePoleLaurent_natCast c 3)
  have hu2 : u ^ 2 = HahnSeries.single (-2 : ℤ) (1 : ℂ) := by
    rw [sq, HahnSeries.single_mul_single, mul_one]; norm_num
  have hu3 : u ^ 3 = HahnSeries.single (-3 : ℤ) (1 : ℂ) := by
    rw [pow_succ, hu2, HahnSeries.single_mul_single, mul_one]; norm_num
  have hcub : S ^ 3 = u ^ 3 +
      (u ^ 2 * (P : LaurentSeries ℂ) + u ^ 2 * (P : LaurentSeries ℂ) +
        u ^ 2 * (P : LaurentSeries ℂ)) +
      (u * (P : LaurentSeries ℂ) ^ 2 + u * (P : LaurentSeries ℂ) ^ 2 +
        u * (P : LaurentSeries ℂ) ^ 2) +
      (P : LaurentSeries ℂ) ^ 3 := by
    rw [hS]; ring
  have ht0 : (u ^ 3).coeff (3 : ℤ) = 0 := by rw [hu3, HahnSeries.coeff_single_of_ne (by decide)]
  have ht1 : (u ^ 2 * (P : LaurentSeries ℂ)).coeff (3 : ℤ) = c 5 := by
    rw [hu2, HahnSeries.coeff_single_mul, one_mul,
      show (3 : ℤ) - (-2 : ℤ) = (5 : ℕ) by decide,
      LaurentSeries.coeff_coe_powerSeries, hP]
  have hP2 : ∀ m : ℕ, PowerSeries.coeff m (P * P) =
      ∑ k ∈ Finset.range (m + 1), c k * c (m - k) := by
    intro m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i P * PowerSeries.coeff j P)]
    simp only [hP]
  have ht2 : (u * (P : LaurentSeries ℂ) ^ 2).coeff (3 : ℤ) = 2 * c 1 * c 3 := by
    rw [show (P : LaurentSeries ℂ) ^ 2 = ((P * P : PowerSeries ℂ) : LaurentSeries ℂ) by
        push_cast; rw [sq],
      HahnSeries.coeff_single_mul, one_mul, show (3 : ℤ) - (-1 : ℤ) = (4 : ℕ) by decide,
      LaurentSeries.coeff_coe_powerSeries, hP2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc2]
    ring
  have ht3 : ((P : LaurentSeries ℂ) ^ 3).coeff (3 : ℤ) = c 1 ^ 3 := by
    rw [show (P : LaurentSeries ℂ) ^ 3 = ((P * (P * P) : PowerSeries ℂ) : LaurentSeries ℂ) by
        push_cast; ring,
      show (3 : ℤ) = (3 : ℕ) by rfl,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i P * PowerSeries.coeff j (P * P))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hP, hP2, hc0, hc2]
    ring
  rw [hcub, show ((3 : ℕ) : ℤ) = 3 by rfl, hlin]
  simp only [HahnSeries.coeff_add, ht0, ht1, ht2, ht3]
  ring

/-- Fourth identity in **Equation (17)** (`\label{eq-17}`, line 436): cubic relation among the
Grunsky coefficients of the odd square-root transform $f_2$,
$$3\omega_{15} - 3\omega_{11}\omega_{13} + \omega_{11}^3 - 3\omega_{33} = 0.$$ -/
theorem oddGrunskyCoeff_three_three_relation {f : ℂ → ℂ} (hf : IsSchlicht f) :
    3 * oddGrunskyCoeff f 1 5 - 3 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
      (oddGrunskyCoeff f 1 1) ^ 3 - 3 * oddGrunskyCoeff f 3 3 = 0 := by
  have hc0 : oddInvLaurentCoeff f 0 = 0 :=
    oddInvLaurentCoeff_even_eq_zero hf (⟨0, rfl⟩ : Even 0)
  have hc2 : oddInvLaurentCoeff f 2 = 0 := oddInvLaurentCoeff_even_eq_zero hf (by decide)
  have hg33 := grunskyCoeff_three_three_of_even_zero hc0 hc2
  have hw11 : oddGrunskyCoeff f 1 1 = -oddInvLaurentCoeff f 1 :=
    oddGrunskyCoeff_one_left f (by decide)
  have hw13 : oddGrunskyCoeff f 1 3 = -oddInvLaurentCoeff f 3 :=
    oddGrunskyCoeff_one_left f (by decide)
  have hw15 : oddGrunskyCoeff f 1 5 = -oddInvLaurentCoeff f 5 :=
    oddGrunskyCoeff_one_left f (by decide)
  rw [hw11, hw13, hw15, oddGrunskyCoeff_def, hg33]
  push_cast
  ring

private lemma oddInvLaurentCoeff_taylor_relations {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 2 = -2 * oddInvLaurentCoeff f 1 ∧
      taylorCoeffZero f 3 = -2 * oddInvLaurentCoeff f 3 + 3 * (oddInvLaurentCoeff f 1) ^ 2 ∧
      taylorCoeffZero f 4 = -2 * oddInvLaurentCoeff f 5 +
        6 * oddInvLaurentCoeff f 1 * oddInvLaurentCoeff f 3 -
        4 * (oddInvLaurentCoeff f 1) ^ 3 := by
  have hh := oddSqrtLift_isSchlicht hf
  set q : ℂ → ℂ := fun z ↦ (dslope (oddSqrtLift f) 0 z)⁻¹
  set d : ℂ → ℂ := dslope f 0
  set D : ℂ → ℂ := fun z ↦ d (z ^ 2)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    differentiableOn_inv_dslope_oddSqrtLift hf
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf.differentiableOn
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    hd_diff.comp (differentiableOn_id.pow 2) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hq2_diff : DifferentiableOn ℂ (fun z ↦ q z * q z) (Metric.ball 0 1) := hq_diff.mul hq_diff
  have hprod_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, (q z * q z) * D z = 1 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [q, D, d, dslope_same, hh.deriv_zero, hf.deriv_zero]
    · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      have hds_ne : dslope (oddSqrtLift f) 0 z ≠ 0 := dslope_zero_ne_zero_of_schlicht hh hz
      have hhz_ne : oddSqrtLift f z ≠ 0 := by
        intro h0
        apply hds_ne
        rw [dslope_of_ne _ hz0, slope_def_field, hh.map_zero, h0, sub_zero, zero_div]
      dsimp [q, D, d]
      rw [dslope_of_ne _ hz0, dslope_of_ne _ hz2, slope_def_field, slope_def_field,
        hh.map_zero, hf.map_zero, sub_zero, sub_zero, sub_zero, sub_zero, ← oddSqrtLift_sq hf hz]
      field_simp [hz0, hhz_ne]
  have hcoeff_prod_zero : ∀ n : ℕ, 1 ≤ n →
      taylorCoeffZero (fun z ↦ (q z * q z) * D z) n = 0 := by
    intro n hn
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) * z ^ m) ((q z * q z) * D z) := by
      intro z hz
      rw [hprod_one z hz]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_
      cases m <;> simp
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n, ite_eq_right_iff.mpr (by omega)]
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; simp [q, dslope_same, hh.deriv_zero]
  have hq_odd : ∀ m : ℕ, Odd m → taylorCoeffZero q m = 0 := fun m hm ↦
    taylorCoeffZero_odd_eq_zero_of_even hq_diff (fun z hz ↦ inv_dslope_oddSqrtLift_even hf hz) hm
  have hq1 : taylorCoeffZero q 1 = 0 := hq_odd 1 ⟨0, by omega⟩
  have hq3 : taylorCoeffZero q 3 = 0 := hq_odd 3 ⟨1, by omega⟩
  have hq5 : taylorCoeffZero q 5 = 0 := hq_odd 5 ⟨2, by omega⟩
  have hq2_val : taylorCoeffZero q 2 = oddInvLaurentCoeff f 1 := by rw [oddInvLaurentCoeff_def]
  have hq4_val : taylorCoeffZero q 4 = oddInvLaurentCoeff f 3 := by rw [oddInvLaurentCoeff_def]
  have hq6_val : taylorCoeffZero q 6 = oddInvLaurentCoeff f 5 := by rw [oddInvLaurentCoeff_def]
  have hD_even : ∀ k : ℕ, taylorCoeffZero D (2 * k) = taylorCoeffZero f (k + 1) := by
    intro k
    rw [taylorCoeffZero_comp_sq hd_diff (2 * k),
      ite_eq_left_iff.mpr (fun h ↦ (h ⟨k, by omega⟩).elim),
      show (2 * k) / 2 = k by omega, taylorCoeffZero_dslope_zero hf]
  have hD_odd : ∀ k : ℕ, taylorCoeffZero D (2 * k + 1) = 0 := by
    intro k
    rw [taylorCoeffZero_comp_sq hd_diff (2 * k + 1), ite_eq_right_iff.mpr]
    rintro ⟨m, hm⟩
    omega
  have hD0 : taylorCoeffZero D 0 = 1 := by
    rw [hD_even 0, taylorCoeffZero_one, hf.deriv_zero]
  have hD1 : taylorCoeffZero D 1 = 0 := hD_odd 0
  have hD2 : taylorCoeffZero D 2 = taylorCoeffZero f 2 := hD_even 1
  have hD3 : taylorCoeffZero D 3 = 0 := hD_odd 1
  have hD4 : taylorCoeffZero D 4 = taylorCoeffZero f 3 := hD_even 2
  have hD5 : taylorCoeffZero D 5 = 0 := hD_odd 2
  have hD6 : taylorCoeffZero D 6 = taylorCoeffZero f 4 := hD_even 3
  have hs0 : taylorCoeffZero (fun z ↦ q z * q z) 0 = 1 := by
    rw [taylorCoeffZero_mul hq_diff hq_diff 0]; simp [hq0]
  have hs2 : taylorCoeffZero (fun z ↦ q z * q z) 2 = 2 * oddInvLaurentCoeff f 1 := by
    rw [taylorCoeffZero_mul hq_diff hq_diff 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq2_val]
    ring
  have hs4 : taylorCoeffZero (fun z ↦ q z * q z) 4 =
      2 * oddInvLaurentCoeff f 3 + (oddInvLaurentCoeff f 1) ^ 2 := by
    rw [taylorCoeffZero_mul hq_diff hq_diff 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq2_val, hq3, hq4_val]
    ring
  have hs6 : taylorCoeffZero (fun z ↦ q z * q z) 6 =
      2 * oddInvLaurentCoeff f 5 + 2 * oddInvLaurentCoeff f 1 * oddInvLaurentCoeff f 3 := by
    rw [taylorCoeffZero_mul hq_diff hq_diff 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq2_val, hq3, hq4_val,
      hq5, hq6_val]
    ring
  have heq2 := hcoeff_prod_zero 2 (by decide)
  rw [taylorCoeffZero_mul hq2_diff hD_diff 2] at heq2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hs0, hs2, hD0, hD1, hD2] at heq2
  have ha2 : taylorCoeffZero f 2 = -2 * oddInvLaurentCoeff f 1 := by linear_combination heq2
  have heq4 := hcoeff_prod_zero 4 (by decide)
  rw [taylorCoeffZero_mul hq2_diff hD_diff 4] at heq4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hs0, hs2, hs4,
    hD0, hD1, hD2, hD3, hD4] at heq4
  have ha3 : taylorCoeffZero f 3 =
      -2 * oddInvLaurentCoeff f 3 + 3 * (oddInvLaurentCoeff f 1) ^ 2 := by
    linear_combination heq4 - 2 * oddInvLaurentCoeff f 1 * ha2
  have heq6 := hcoeff_prod_zero 6 (by decide)
  rw [taylorCoeffZero_mul hq2_diff hD_diff 6] at heq6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hs0, hs2, hs4, hs6,
    hD0, hD1, hD2, hD3, hD4, hD5, hD6] at heq6
  have ha4 : taylorCoeffZero f 4 = -2 * oddInvLaurentCoeff f 5 +
      6 * oddInvLaurentCoeff f 1 * oddInvLaurentCoeff f 3 -
      4 * (oddInvLaurentCoeff f 1) ^ 3 := by
    linear_combination heq6 - 2 * oddInvLaurentCoeff f 1 * ha3 -
      (2 * oddInvLaurentCoeff f 3 + (oddInvLaurentCoeff f 1) ^ 2) * ha2
  exact ⟨ha2, ha3, ha4⟩

/-- First identity in **Equation (17)** (`\label{eq-17}`, line 433): $a_2 = 2\omega_{11}$. -/
theorem taylorCoeffZero_two_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 2 = 2 * oddGrunskyCoeff f 1 1 := by
  rw [(oddInvLaurentCoeff_taylor_relations hf).1, oddGrunskyCoeff_one_left f (by decide)]
  ring

/-- Second identity in **Equation (17)** (`\label{eq-17}`, line 434):
$a_3 = 2\omega_{13} + 3\omega_{11}^2$. -/
theorem taylorCoeffZero_three_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 3 = 2 * oddGrunskyCoeff f 1 3 + 3 * (oddGrunskyCoeff f 1 1) ^ 2 := by
  rw [(oddInvLaurentCoeff_taylor_relations hf).2.1,
    oddGrunskyCoeff_one_left f (by decide), oddGrunskyCoeff_one_left f (by decide)]
  ring

/-- Third identity in **Equation (17)** (`\label{eq-17}`, line 435):
$a_4 = 2\omega_{33} + 8\omega_{11}\omega_{13} + \frac{10}{3}\omega_{11}^3$. -/
theorem taylorCoeffZero_four_eq_oddGrunskyCoeff {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorCoeffZero f 4 = 2 * oddGrunskyCoeff f 3 3 +
      8 * oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3 +
      (10 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 3 := by
  have hrel := oddGrunskyCoeff_three_three_relation hf
  have ha4 := (oddInvLaurentCoeff_taylor_relations hf).2.2
  rw [oddGrunskyCoeff_one_left f (by decide), oddGrunskyCoeff_one_left f (by decide),
    oddGrunskyCoeff_one_left f (by decide)] at hrel
  rw [ha4, oddGrunskyCoeff_one_left f (by decide), oddGrunskyCoeff_one_left f (by decide)]
  linear_combination (2 / 3 : ℂ) * hrel

/-- First Grunsky expression for the first-order Schwarzian derivative at $0$ (lines 451–454):
$$S'_f(0) = 48\left(\omega_{33} - \frac{1}{3}\omega_{11}^3\right).$$ -/
theorem deriv_schwarzian_zero_eq_oddGrunskyCoeff_three_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    deriv (TauCeti.schwarzian f) 0 =
      48 * (oddGrunskyCoeff f 3 3 - (1 / 3 : ℂ) * (oddGrunskyCoeff f 1 1) ^ 3) := by
  rw [deriv_schwarzian_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic,
    taylorCoeffZero_two_eq_oddGrunskyCoeff hf, taylorCoeffZero_three_eq_oddGrunskyCoeff hf,
    taylorCoeffZero_four_eq_oddGrunskyCoeff hf]
  ring

/-- Second Grunsky expression for the first-order Schwarzian derivative at $0$ (line 459):
$$S'_f(0) = 48(\omega_{15} - \omega_{11}\omega_{13}).$$ -/
theorem deriv_schwarzian_zero_eq_oddGrunskyCoeff_one_five {f : ℂ → ℂ} (hf : IsSchlicht f) :
    deriv (TauCeti.schwarzian f) 0 =
      48 * (oddGrunskyCoeff f 1 5 - oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3) := by
  rw [deriv_schwarzian_zero_eq_oddGrunskyCoeff_three_three hf]
  linear_combination -16 * oddGrunskyCoeff_three_three_relation hf

/-! ### 5. Maximization of $g(x, y)$ on $\Omega$ and Theorem 5 -/

/-- Auxiliary function $g(x, y) = \frac{1}{\sqrt{5}}\sqrt{1 - x^2 - 3 y^2} + x y$ appearing in
the proof of Theorem 5 (line 466). -/
noncomputable def grunskyAuxG (x y : ℝ) : ℝ :=
  (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x * y

/-- Definitional unfolding of `grunskyAuxG`. -/
theorem grunskyAuxG_def :
    grunskyAuxG = fun x y ↦ (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x * y := by
  funext x y
  rw [grunskyAuxG]

/-- Pointwise evaluation of `grunskyAuxG`. -/
@[simp]
theorem grunskyAuxG_apply (x y : ℝ) :
    grunskyAuxG x y = (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) + x * y := by
  rw [grunskyAuxG]

/-- Domain $\Omega = \{(x, y) : 0 \le x \le 1,\; 0 \le y \le \frac{1}{\sqrt{3}}\sqrt{1 - x^2}\}$
for the maximization of `grunskyAuxG` (line 467). -/
def grunskyDomainOmega : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)}

/-- Definitional unfolding of `grunskyDomainOmega`. -/
theorem grunskyDomainOmega_def :
    grunskyDomainOmega =
      {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)} := by
  rw [grunskyDomainOmega]

/-- Membership characterization for `grunskyDomainOmega`. -/
@[simp]
theorem mem_grunskyDomainOmega_iff {p : ℝ × ℝ} :
    p ∈ grunskyDomainOmega ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2) := by
  rw [grunskyDomainOmega_def]
  rfl

private lemma sq_add_three_mul_sq_le_one_of_mem_grunskyDomainOmega {p : ℝ × ℝ}
    (hp : p ∈ grunskyDomainOmega) : p.1 ^ 2 + 3 * p.2 ^ 2 ≤ 1 := by
  rcases mem_grunskyDomainOmega_iff.mp hp with ⟨hx0, hx1, hy0, hy1⟩
  have h1x : 0 ≤ 1 - p.1 ^ 2 := by nlinarith
  have hsq : p.2 ^ 2 ≤ ((1 / Real.sqrt 3) * Real.sqrt (1 - p.1 ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hy0 hy1 2
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt h1x] at hsq
  linarith

private lemma mem_grunskyDomainOmega_of_sq_add_three_mul_sq_le_one {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + 3 * y ^ 2 ≤ 1) :
    (x, y) ∈ grunskyDomainOmega := by
  rw [mem_grunskyDomainOmega_iff]
  refine ⟨hx, ?_, hy, ?_⟩
  · nlinarith
  · have h3y : 3 * y ^ 2 ≤ 1 - x ^ 2 := by linarith
    have hy_sq : y ^ 2 ≤ (1 - x ^ 2) / 3 := by linarith
    have hsqrt : y ≤ Real.sqrt ((1 - x ^ 2) / 3) := by
      rw [← Real.sqrt_sq hy]
      exact Real.sqrt_le_sqrt hy_sq
    rw [Real.sqrt_div (by nlinarith)] at hsqrt
    simpa [one_div, inv_mul_eq_div] using hsqrt

/-- Left boundary estimate on $\Omega$ (line 497):
$g(0, y) = \frac{1}{\sqrt{5}}\sqrt{1 - 3 y^2} \le \frac{1}{\sqrt{5}}$. -/
theorem grunskyAuxG_zero_left (y : ℝ) :
    grunskyAuxG 0 y = (1 / Real.sqrt 5) * Real.sqrt (1 - 3 * y ^ 2) ∧
      grunskyAuxG 0 y ≤ 1 / Real.sqrt 5 := by
  have hval : grunskyAuxG 0 y = (1 / Real.sqrt 5) * Real.sqrt (1 - 3 * y ^ 2) := by
    simp [grunskyAuxG_apply]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hsqrt : Real.sqrt (1 - 3 * y ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - 3 * y ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 5 := by positivity
  nlinarith

/-- Right boundary evaluation on $\Omega$ (line 498): $g(1, y) = 0$ for $(1, y) \in \Omega$. -/
theorem grunskyAuxG_one_left {y : ℝ} (hy : (1, y) ∈ grunskyDomainOmega) :
    grunskyAuxG 1 y = 0 := by
  have hy0 : y = 0 := by
    rcases mem_grunskyDomainOmega_iff.mp hy with ⟨_, _, hy_ge, hy_le⟩
    simp only [one_pow, sub_self, Real.sqrt_zero, mul_zero] at hy_le
    linarith
  simp [hy0]

/-- Bottom boundary estimate on $\Omega$ (line 499):
$g(x, 0) = \frac{1}{\sqrt{5}}\sqrt{1 - x^2} \le \frac{1}{\sqrt{5}}$. -/
theorem grunskyAuxG_zero_right (x : ℝ) :
    grunskyAuxG x 0 = (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2) ∧
      grunskyAuxG x 0 ≤ 1 / Real.sqrt 5 := by
  have hval : grunskyAuxG x 0 = (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2) := by
    simp [grunskyAuxG_apply]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hsqrt : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 5 := by positivity
  nlinarith

/-- Upper curved boundary estimate on $\Omega$ (line 500): for $0 \le x \le 1$,
$g(x, \frac{1}{\sqrt{3}}\sqrt{1 - x^2}) = \frac{1}{\sqrt{3}} x \sqrt{1 - x^2}
\le g(1/\sqrt{2}, \frac{1}{\sqrt{3}}\sqrt{1 - (1/\sqrt{2})^2}) = \frac{\sqrt{3}}{6}$. -/
theorem grunskyAuxG_upper_boundary_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    grunskyAuxG x ((1 / Real.sqrt 3) * Real.sqrt (1 - x ^ 2)) =
        (1 / Real.sqrt 3) * x * Real.sqrt (1 - x ^ 2) ∧
      grunskyAuxG x ((1 / Real.sqrt 3) * Real.sqrt (1 - x ^ 2)) ≤
        grunskyAuxG (1 / Real.sqrt 2) ((1 / Real.sqrt 3) * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) ∧
      grunskyAuxG (1 / Real.sqrt 2) ((1 / Real.sqrt 3) * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) =
        Real.sqrt 3 / 6 := by
  have hformula : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      grunskyAuxG t ((1 / Real.sqrt 3) * Real.sqrt (1 - t ^ 2)) =
        (1 / Real.sqrt 3) * t * Real.sqrt (1 - t ^ 2) := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hzero : 1 - t ^ 2 - 3 * ((1 / Real.sqrt 3) * Real.sqrt (1 - t ^ 2)) ^ 2 = 0 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt h1t]
      ring
    simp only [grunskyAuxG_apply, hzero, Real.sqrt_zero, mul_zero, zero_add]
    ring
  have hval := hformula x hx0 hx1
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hhalf_ge : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hhalf_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hrt2_pos]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hmax : grunskyAuxG (1 / Real.sqrt 2)
      ((1 / Real.sqrt 3) * Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2)) = Real.sqrt 3 / 6 := by
    rw [hformula (1 / Real.sqrt 2) hhalf_ge hhalf_le]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsq2, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hrt2_pos.ne', hrt3_pos.ne']
    nlinarith [h2, h3]
  refine ⟨hval, ?_, hmax⟩
  rw [hval, hmax]
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hamgm : x * Real.sqrt (1 - x ^ 2) ≤ 1 / 2 := by
    have hsq : 0 ≤ (x - Real.sqrt (1 - x ^ 2)) ^ 2 := sq_nonneg _
    have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x
    nlinarith
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv3 : (1 / Real.sqrt 3) * (1 / 2) = Real.sqrt 3 / 6 := by
    field_simp [hrt3_pos.ne']
    nlinarith [h3]
  have hpos3 : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
  calc (1 / Real.sqrt 3) * x * Real.sqrt (1 - x ^ 2)
      = (1 / Real.sqrt 3) * (x * Real.sqrt (1 - x ^ 2)) := by ring
    _ ≤ (1 / Real.sqrt 3) * (1 / 2) := mul_le_mul_of_nonneg_left hamgm hpos3
    _ = Real.sqrt 3 / 6 := hinv3

/-- The interior critical point $(1/\sqrt{5}, 1/\sqrt{15})$ belongs to $\Omega$. -/
theorem critical_point_mem_grunskyDomainOmega :
    (1 / Real.sqrt 5, 1 / Real.sqrt 15) ∈ grunskyDomainOmega := by
  refine mem_grunskyDomainOmega_of_sq_add_three_mul_sq_le_one (by positivity) (by positivity) ?_
  rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  norm_num

/-- Evaluation of $g$ and $48 g$ at the interior critical point $(1/\sqrt{5}, 1/\sqrt{15})$:
$g(1/\sqrt{5}, 1/\sqrt{15}) = \frac{4\sqrt{3}}{15}$ and
$48 g(1/\sqrt{5}, 1/\sqrt{15}) = \frac{64}{5}\sqrt{3}$. -/
theorem grunskyAuxG_critical_point :
    grunskyAuxG (1 / Real.sqrt 5) (1 / Real.sqrt 15) = 4 * Real.sqrt 3 / 15 ∧
      48 * grunskyAuxG (1 / Real.sqrt 5) (1 / Real.sqrt 15) = (64 / 5) * Real.sqrt 3 := by
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h15 : Real.sqrt 15 = Real.sqrt 5 * Real.sqrt 3 := by
    rw [show (15 : ℝ) = 5 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hval : grunskyAuxG (1 / Real.sqrt 5) (1 / Real.sqrt 15) = 4 * Real.sqrt 3 / 15 := by
    simp only [grunskyAuxG_apply]
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15),
      show (1 : ℝ) - 1 / 5 - 3 * (1 / 15) = 3 / 5 by norm_num,
      Real.sqrt_div (by norm_num), h15]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [h5.ne', h3.ne']
    nlinarith [hs5, hs3]
  refine ⟨hval, ?_⟩
  rw [hval]
  ring

/-- Global maximum of `grunskyAuxG` on $\Omega$: $g(x, y) \le \frac{4\sqrt{3}}{15}$ for all
$(x, y) \in \Omega$, proved via the exact sum-of-squares completion
$$\frac{4\sqrt{3}}{15} - g(x, y) = \frac{1}{2\sqrt{3}}(x - \sqrt{3} y)^2 +
  \frac{1}{2\sqrt{3}}\left(\sqrt{1 - x^2 - 3 y^2} - \sqrt{\frac{3}{5}}\right)^2 \ge 0.$$ -/
theorem grunskyAuxG_le_on_omega {p : ℝ × ℝ} (hp : p ∈ grunskyDomainOmega) :
    grunskyAuxG p.1 p.2 ≤ 4 * Real.sqrt 3 / 15 := by
  have hle : p.1 ^ 2 + 3 * p.2 ^ 2 ≤ 1 := sq_add_three_mul_sq_le_one_of_mem_grunskyDomainOmega hp
  set u : ℝ := Real.sqrt (1 - p.1 ^ 2 - 3 * p.2 ^ 2)
  have hu_sq : u ^ 2 = 1 - p.1 ^ 2 - 3 * p.2 ^ 2 := Real.sq_sqrt (by linarith)
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdiff : 4 * Real.sqrt 3 / 15 - grunskyAuxG p.1 p.2 =
      (1 / (2 * Real.sqrt 3)) * (p.1 - Real.sqrt 3 * p.2) ^ 2 +
      (1 / (2 * Real.sqrt 3)) * (u - Real.sqrt 3 / Real.sqrt 5) ^ 2 := by
    simp only [grunskyAuxG_apply]
    change 4 * Real.sqrt 3 / 15 - ((1 / Real.sqrt 5) * u + p.1 * p.2) = _
    field_simp [h3.ne', h5.ne']
    ring_nf
    rw [hu_sq, hs3, hs5]
    ring
  have hnonneg : 0 ≤ (1 / (2 * Real.sqrt 3)) * (p.1 - Real.sqrt 3 * p.2) ^ 2 +
      (1 / (2 * Real.sqrt 3)) * (u - Real.sqrt 3 / Real.sqrt 5) ^ 2 := by positivity
  linarith

/-- Scaled global maximum on $\Omega$: $48 g(x, y) \le \frac{64}{5}\sqrt{3}$ for all
$(x, y) \in \Omega$. -/
theorem mul_grunskyAuxG_le_on_omega {p : ℝ × ℝ} (hp : p ∈ grunskyDomainOmega) :
    48 * grunskyAuxG p.1 p.2 ≤ (64 / 5) * Real.sqrt 3 := by
  have h := grunskyAuxG_le_on_omega hp
  linarith

/-- **Theorem 5** (`\label{th5}`, `MONT-2026-3-v1.tex`, lines 444–446): for every univalent
function $f \in \mathcal{S}$ (`Complex.IsSchlicht f`), the first-order Schwarzian derivative at
the origin satisfies
$$|S'_f(0)| \le \frac{64}{5}\sqrt{3}.$$ -/
theorem theorem_five_schlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ ≤ (64 / 5) * Real.sqrt 3 := by
  set x : ℝ := ‖oddGrunskyCoeff f 1 1‖
  set y : ℝ := ‖oddGrunskyCoeff f 1 3‖
  set z : ℝ := ‖oddGrunskyCoeff f 1 5‖
  have hgr : x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 ≤ 1 := grunsky_first_row_ineq hf
  have hxy : x ^ 2 + 3 * y ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
  have hmem : (x, y) ∈ grunskyDomainOmega :=
    mem_grunskyDomainOmega_of_sq_add_three_mul_sq_le_one (norm_nonneg _) (norm_nonneg _) hxy
  have hz0 : 0 ≤ z := norm_nonneg _
  have hz_le : z ≤ (1 / Real.sqrt 5) * Real.sqrt (1 - x ^ 2 - 3 * y ^ 2) := by
    have hz_sq : z ^ 2 ≤ (1 - x ^ 2 - 3 * y ^ 2) / 5 := by linarith
    have hsqrt : z ≤ Real.sqrt ((1 - x ^ 2 - 3 * y ^ 2) / 5) := by
      rw [← Real.sqrt_sq hz0]
      exact Real.sqrt_le_sqrt hz_sq
    rw [Real.sqrt_div (by linarith)] at hsqrt
    simpa [one_div, inv_mul_eq_div] using hsqrt
  have hstep1 : ‖deriv (TauCeti.schwarzian f) 0‖ ≤ 48 * grunskyAuxG x y := by
    rw [deriv_schwarzian_zero_eq_oddGrunskyCoeff_one_five hf, norm_mul, Complex.norm_ofNat]
    have htri : ‖oddGrunskyCoeff f 1 5 - oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3‖ ≤
        z + x * y := by
      calc ‖oddGrunskyCoeff f 1 5 - oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3‖
          ≤ ‖oddGrunskyCoeff f 1 5‖ + ‖oddGrunskyCoeff f 1 1 * oddGrunskyCoeff f 1 3‖ :=
            norm_sub_le _ _
        _ = z + x * y := by rw [norm_mul]
    simp only [grunskyAuxG_apply]
    linarith
  exact hstep1.trans (mul_grunskyAuxG_le_on_omega hmem)

end Papers.arxiv_2606_03433
