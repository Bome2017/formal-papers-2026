module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousAperiodic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Irrational Linear Torus Windings, Ergodicity, and Flow Parallelograms

This module formalizes the dynamical, Diophantine, and geometric ingredients for Section 5 of
Podvigin and Ryzhikov (`arXiv:2601.21404`): the linear torus winding flow
$T_t(x, y) = (x + t, y + c t) \pmod{1}$ on `UnitAddTorus (Fin 2)` with Haar probability measure
`volume`, its Fourier-analytic ergodicity for irrational slopes $c \in \mathbb{R}$,
continued-fraction rational approximations with $|c - p/q| \cdot q^2 \le 2/3$, and the
flow-aligned parallelogram coordinate map $\Phi_c(v, s) = (s \bmod 1, v + c s \bmod 1)$.

## Main declarations

- `Papers.arxiv_2601_21404.torusWindingFlow`: linear torus winding flow $T_t(x, y) =
  (x + t, y + c t) \pmod{1}$ on `UnitAddTorus (Fin 2)`.
- `Papers.arxiv_2601_21404.isErgodicSemiflow_torusWindingFlow`: Fourier-analytic proof that
  `torusWindingFlow c` is an ergodic semiflow on `(UnitAddTorus (Fin 2), volume)` whenever `c` is
  irrational.
- `Papers.arxiv_2601_21404.exists_coprime_rat_approx_two_thirds`: continued-fraction existence of
  arbitrarily large coprime denominators $q \ge M$ with $0 < |c - p/q| \cdot q^2 \le 2/3$.
- `Papers.arxiv_2601_21404.torusParallelogramMap`: flow-aligned parallelogram coordinate map
  $\Phi_c(v, s) = (s \bmod 1, v + c s \bmod 1)$ on `UnitAddTorus (Fin 2)`, together with
  injectivity and change-of-variables integration.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21404

section TorusWindingErgodicity

/-- Linear torus winding flow $T_t(x, y) = (x + t, y + c t) \pmod{1}$ on `UnitAddTorus (Fin 2)`
along the velocity vector $(1, c)$. -/
noncomputable def torusWindingFlow (c : ℝ) (t : ℝ) (z : UnitAddTorus (Fin 2)) :
    UnitAddTorus (Fin 2) :=
  @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
    (MeasureTheory.torusLinearAddAction ![1, c]).toVAdd t z

/-- Definitional expansion of `torusWindingFlow`. -/
theorem torusWindingFlow_def (c : ℝ) (t : ℝ) (z : UnitAddTorus (Fin 2)) :
    torusWindingFlow c t z =
      @VAdd.vadd ℝ (UnitAddTorus (Fin 2))
        (MeasureTheory.torusLinearAddAction ![1, c]).toVAdd t z := by
  unfold torusWindingFlow; rfl

/-- Coordinatewise evaluation of `torusWindingFlow`. -/
@[simp]
theorem torusWindingFlow_apply (c : ℝ) (t : ℝ) (z : UnitAddTorus (Fin 2)) (i : Fin 2) :
    torusWindingFlow c t z i = ((t * (![1, c] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle) + z i :=
  MeasureTheory.torusLinearAddAction_vadd ![1, c] t z i

/-- Identity law at $t = 0$ for `torusWindingFlow`. -/
@[simp]
theorem torusWindingFlow_zero (c : ℝ) (z : UnitAddTorus (Fin 2)) :
    torusWindingFlow c 0 z = z :=
  (MeasureTheory.torusLinearAddAction ![1, c]).zero_vadd z

/-- Group law for `torusWindingFlow` at all real times $s, t \in \mathbb{R}$. -/
theorem torusWindingFlow_add (c s t : ℝ) (z : UnitAddTorus (Fin 2)) :
    torusWindingFlow c (s + t) z = torusWindingFlow c t (torusWindingFlow c s z) := by
  rw [add_comm]; exact (MeasureTheory.torusLinearAddAction ![1, c]).add_vadd t s z

/-- Joint measurability of `torusWindingFlow c` on `ℝ × UnitAddTorus (Fin 2)`. -/
theorem measurable_torusWindingFlow (c : ℝ) :
    Measurable (Function.uncurry (torusWindingFlow c)) :=
  (MeasureTheory.measurableVAdd₂_torusLinear ![1, c]).measurable_vadd

private lemma irrational_linear_comb_ne_zero {c : ℝ} (hc : Irrational c) {k₀ k₁ : ℤ}
    (hk : ![k₀, k₁] ≠ (0 : Fin 2 → ℤ)) : (k₀ : ℝ) + c * (k₁ : ℝ) ≠ 0 := by
  intro heq
  by_cases hk₁ : k₁ = 0
  · subst hk₁; simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at heq
    exact hk (by ext i; fin_cases i <;> simp [heq])
  · apply hc.ne_rat (-(k₀ : ℚ) / (k₁ : ℚ))
    have hk₁R : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₁
    push_cast; rw [eq_div_iff hk₁R]; linarith

/-- Fourier-analytic ergodicity of the linear torus winding flow: for every irrational slope
$c \in \mathbb{R}$, `torusWindingFlow c` is an ergodic semiflow on `UnitAddTorus (Fin 2)` with
respect to Haar probability measure `volume`. -/
theorem isErgodicSemiflow_torusWindingFlow {c : ℝ} (hc : Irrational c) :
    MeasureTheory.IsErgodicSemiflow (torusWindingFlow c) volume := by
  rw [MeasureTheory.isErgodicSemiflow_iff]; intro A hA_meas hA_inv
  let μ₀ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hvol : (volume : Measure (UnitAddTorus (Fin 2))) = μ₀ :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  let indA : UnitAddTorus (Fin 2) → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let constA : UnitAddTorus (Fin 2) → ℂ := fun _ ↦ (volume.real A : ℂ)
  have hindA_memLp : MemLp indA 2 μ₀ :=
    MemLp.of_bound ((measurable_const.indicator hA_meas).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ A <;> simp [indA, hz])
  have hconstA_memLp : MemLp constA 2 μ₀ := memLp_const _
  have hcoeff_zero : UnitAddTorus.mFourierCoeff indA 0 = UnitAddTorus.mFourierCoeff constA 0 := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
      UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul, indA, constA]
    rw [integral_indicator hA_meas, integral_const]; simp [Measure.real]
  have hcoeff_nonzero : ∀ n : Fin 2 → ℤ, n ≠ 0 →
      UnitAddTorus.mFourierCoeff indA n = UnitAddTorus.mFourierCoeff constA n := by
    intro n hn
    have hconst_n : UnitAddTorus.mFourierCoeff constA n = 0 := by
      have h0 := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (0 : Fin 2 → ℤ) n
      rw [UnitAddTorus.mFourier_zero, Pi.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)] at h0
      rw [show constA = (volume.real A : ℂ) • ⇑(1 : C(UnitAddTorus (Fin 2), ℂ)) by
        ext z; simp [constA], UnitAddTorus.mFourierCoeff_smul, h0, smul_zero]
    rw [hconst_n]; let k₀ : ℤ := n 0; let k₁ : ℤ := n 1
    have hfreq_ne : (k₀ : ℝ) + c * (k₁ : ℝ) ≠ 0 :=
      irrational_linear_comb_ne_zero hc ((by ext i; fin_cases i <;> rfl : n = ![k₀, k₁]) ▸ hn)
    let t₀ : ℝ := 1 / (2 * |(k₀ : ℝ) + c * (k₁ : ℝ)|)
    have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
    let v₀ : UnitAddTorus (Fin 2) := fun i ↦ ((t₀ * (![1, c] : Fin 2 → ℝ) i : ℝ) : UnitAddCircle)
    have hshift_eq : (fun z : UnitAddTorus (Fin 2) ↦ indA (z + v₀)) = indA := by
      ext z; have hz_eq : z + v₀ = torusWindingFlow c t₀ z := by
        ext i; rw [Pi.add_apply, torusWindingFlow_apply, add_comm]
      rw [hz_eq]; dsimp only [indA]; rw [← Set.indicator_comp_right, hA_inv t₀ ht₀_pos.le]; rfl
    have heig := UnitAddTorus.mFourierCoeff_comp_add indA v₀ n; rw [hshift_eq] at heig
    have hphase : UnitAddTorus.mFourier n v₀ = (-1 : ℂ) := by
      change (∏ i : Fin 2, fourier (n i) (v₀ i)) = (-1 : ℂ)
      simp only [v₀, fourier_coe_apply, ← Complex.exp_sum, Complex.ofReal_one, div_one]
      have hsum : ∑ i : Fin 2, 2 * ↑Real.pi * Complex.I * ↑(n i) *
          ↑(t₀ * (![1, c] : Fin 2 → ℝ) i) =
          (2 : ℂ) * Real.pi * Complex.I * (((k₀ : ℝ) + c * (k₁ : ℝ)) * t₀ : ℝ) := by
        rw [Fin.sum_univ_two]; dsimp only [k₀, k₁]; push_cast; ring
      rw [hsum]; rcases lt_or_gt_of_ne hfreq_ne with hneg | hpos
      · rw [show ((k₀ : ℝ) + c * (k₁ : ℝ)) * t₀ = -(1 / 2) by
          dsimp only [t₀]; rw [abs_of_neg hneg]; field_simp [hfreq_ne]]; push_cast
        rw [show (2 : ℂ) * Real.pi * Complex.I * (-(1 / 2)) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      · rw [show ((k₀ : ℝ) + c * (k₁ : ℝ)) * t₀ = 1 / 2 by
          dsimp only [t₀]; rw [abs_of_pos hpos]; field_simp [hfreq_ne]]; push_cast
        rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I]
    rw [hphase, smul_eq_mul] at heig
    exact (mul_eq_zero.mp (show (2 : ℂ) * UnitAddTorus.mFourierCoeff indA n = 0 by
      linear_combination heig)).resolve_left (by norm_num)
  have hm_congr : ∀ (f : UnitAddTorus (Fin 2) → ℂ) (hf : MemLp f 2 μ₀) (n : Fin 2 → ℤ),
      UnitAddTorus.mFourierCoeff (hf.toLp f) n = UnitAddTorus.mFourierCoeff f n := fun f hf n ↦ by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hvol]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
  have hL2_eq : hindA_memLp.toLp indA = hconstA_memLp.toLp constA := by
    apply UnitAddTorus.mFourierBasis.repr.injective; ext n
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr,
      hm_congr indA hindA_memLp n, hm_congr constA hconstA_memLp n]
    rcases eq_or_ne n 0 with rfl | hn; exacts [hcoeff_zero, hcoeff_nonzero n hn]
  have hae : indA =ᵐ[volume] constA := by
    rw [hvol]; exact (hindA_memLp.coeFn_toLp).symm.trans
      ((Filter.EventuallyEq.of_eq (congrArg (⇑) hL2_eq)).trans hconstA_memLp.coeFn_toLp)
  obtain ⟨z₀, hz₀⟩ := hae.exists; by_cases hz₀A : z₀ ∈ A
  · right; have hvol1 : volume.real A = 1 :=
      Complex.ofReal_inj.mp (by simpa [indA, constA, hz₀A] using hz₀.symm)
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at hvol1
    rw [measure_compl hA_meas (measure_ne_top volume A), hvol1, measure_univ, tsub_self]
  · left; exact (measureReal_eq_zero_iff (measure_ne_top volume A)).mp
      (Complex.ofReal_inj.mp (by simpa [indA, constA, hz₀A] using hz₀.symm))

end TorusWindingErgodicity

section DiophantineApproximation

private lemma genContFract_of_irrational_not_terminatedAt {c : ℝ} (hc : Irrational c) (n : ℕ) :
    ¬ (GenContFract.of c).TerminatedAt n := fun hterm ↦
  let ⟨q, hq⟩ := (GenContFract.terminates_iff_rat c).mp ⟨n, hterm⟩; hc.ne_rat q hq

private lemma genContFract_of_contsAux_int {c : ℝ} (hc : Irrational c) :
    ∀ k : ℕ, ∃ A B : ℤ, ((GenContFract.of c).contsAux k).a = (A : ℝ) ∧
      ((GenContFract.of c).contsAux k).b = (B : ℝ) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases k with _ | _ | m
      · exact ⟨1, 0, by simp [GenContFract.contsAux], by simp [GenContFract.contsAux]⟩
      · exact ⟨⌊c⌋, 1, by simp [GenContFract.contsAux, GenContFract.of_h_eq_floor],
          by simp [GenContFract.contsAux]⟩
      · obtain ⟨A₀, B₀, hA₀, hB₀⟩ := ih m (by omega)
        obtain ⟨A₁, B₁, hA₁, hB₁⟩ := ih (m + 1) (by omega)
        obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp
          (genContFract_of_irrational_not_terminatedAt hc m)
        obtain ⟨b, hb⟩ := GenContFract.exists_int_eq_of_partDen (GenContFract.partDen_eq_s_b hgp)
        have hrec := GenContFract.contsAux_recurrence (g := GenContFract.of c) (n := m) hgp rfl rfl
        have hgpa := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hgp)
        refine ⟨b * A₁ + A₀, b * B₁ + B₀, ?_, ?_⟩ <;>
          { rw [hrec, hgpa, hb, hA₀, hA₁, hB₀, hB₁]; push_cast; ring }

/-- For every irrational $c \in \mathbb{R}$ and every bound $M \in \mathbb{N}$, there exist
coprime integers $p \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $M \le q$ and
$0 < |c - p/q| \cdot q^2 \le 2/3$. -/
theorem exists_coprime_rat_approx_two_thirds {c : ℝ} (hc : Irrational c) (M : ℕ) :
    ∃ (p : ℤ) (q : ℕ), M ≤ q ∧ Int.gcd p q = 1 ∧
      0 < |c - (p : ℝ) / (q : ℝ)| ∧ |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 ≤ 2 / 3 := by
  let g := GenContFract.of c
  have hnt : ∀ m : ℕ, ¬ g.TerminatedAt m := genContFract_of_irrational_not_terminatedAt hc
  have hfib_le : ∀ m : ℕ, (Nat.fib (m + 1) : ℝ) ≤ g.dens m := fun m ↦
    GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (hnt (m - 1)))
  let n : ℕ := max M 5
  have hden_ge_M : ∀ m : ℕ, n ≤ m → (M : ℝ) ≤ g.dens m := fun m hm ↦
    (Nat.cast_le.mpr (le_max_left M 5)).trans
      ((Nat.cast_le.mpr (Nat.le_fib_self (le_max_right M 5))).trans
        ((Nat.cast_le.mpr (Nat.fib_mono (by omega))).trans (hfib_le m)))
  have hden_pos : ∀ m : ℕ, 0 < g.dens m := fun m ↦
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos m))) (hfib_le m)
  have hden_rec : g.dens n + g.dens (n + 1) ≤ g.dens (n + 2) := by
    obtain ⟨gp1, hgp1⟩ := Option.ne_none_iff_exists'.mp (hnt (n + 1))
    have hgp1a := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hgp1)
    have hgp1b := GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hgp1)
    have hrec_raw := GenContFract.contsAux_recurrence (g := g) (n := n + 1) hgp1 rfl rfl
    have hd1 : (0 : ℝ) < (g.contsAux (n + 1 + 1)).b := hden_pos (n + 1)
    change (g.contsAux (n + 1)).b + (g.contsAux (n + 1 + 1)).b ≤ (g.contsAux (n + 1 + 2)).b
    rw [hrec_raw, hgp1a]; dsimp only; nlinarith
  have hex_m : ∃ m : ℕ, n ≤ m ∧ g.dens m / g.dens (m + 1) ≤ 2 / 3 := by
    by_cases h32 : 3 * g.dens n ≤ 2 * g.dens (n + 1)
    · exact ⟨n, le_rfl, (div_le_div_iff₀ (hden_pos (n + 1)) (by norm_num)).mpr (by linarith)⟩
    · push Not at h32; exact ⟨n + 1, Nat.le_succ n,
        (div_le_div_iff₀ (hden_pos (n + 2)) (by norm_num)).mpr (by linarith [hden_pos n])⟩
  obtain ⟨m, hm_ge, hm_ratio⟩ := hex_m
  obtain ⟨A, B, hA, hB⟩ := genContFract_of_contsAux_int hc (m + 1)
  obtain ⟨A', B', hA', hB'⟩ := genContFract_of_contsAux_int hc (m + 2)
  change g.nums m = (A : ℝ) at hA; change g.dens m = (B : ℝ) at hB
  change g.nums (m + 1) = (A' : ℝ) at hA'; change g.dens (m + 1) = (B' : ℝ) at hB'
  have hB_pos : 0 < B := Int.cast_pos.mp (hB ▸ hden_pos m)
  have hdet : A * B' - B * A' = (-1 : ℤ) ^ (m + 1) := by
    have hdetR := (SimpContFract.of c).determinant (hnt m)
    change g.nums m * g.dens (m + 1) - g.dens m * g.nums (m + 1) = (-1 : ℝ) ^ (m + 1) at hdetR
    rw [hA, hB', hB, hA'] at hdetR; exact_mod_cast hdetR
  have hcop : IsCoprime A B := by
    rcases neg_one_pow_eq_or ℤ (m + 1) with h1 | hm1
    · rw [h1] at hdet; exact ⟨B', -A', by linear_combination hdet⟩
    · rw [hm1] at hdet; exact ⟨-B', A', by linear_combination -hdet⟩
  let r : ℚ := (A : ℚ) / (B : ℚ)
  have hr_cast : ((r : ℚ) : ℝ) = g.convs m := by
    change ((r : ℚ) : ℝ) = g.nums m / g.dens m; rw [hA, hB]; dsimp only [r]; push_cast; ring
  have hr_den : (r.den : ℤ) = B := by
    have hmul : r.num * B = A * (r.den : ℤ) := by
      have hq : ((r.num : ℚ) / (r.den : ℚ)) = (A : ℚ) / (B : ℚ) := by rw [Rat.num_div_den]
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr r.pos.ne') (Int.cast_ne_zero.mpr hB_pos.ne')] at hq
      exact_mod_cast hq
    exact Int.dvd_antisymm (Nat.cast_nonneg r.den) hB_pos.le
      (by rw [show r = Rat.divInt A B from (Rat.divInt_eq_div A B).symm]; exact Rat.den_dvd A B)
      (hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by linarith⟩)
  have hqR : (r.den : ℝ) = g.dens m :=
    (show ((r.den : ℤ) : ℝ) = (B : ℝ) by exact_mod_cast hr_den).trans hB.symm
  have hpq_eq : (r.num : ℝ) / (r.den : ℝ) = g.convs m := by
    rw [← hr_cast, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  refine ⟨r.num, r.den, Nat.cast_le.mp (hqR ▸ hden_ge_M m hm_ge),
    Nat.coprime_iff_gcd_eq_one.mp r.reduced,
    by rw [hpq_eq, ← hr_cast]; exact abs_pos.mpr (sub_ne_zero.mpr (hc.ne_rat r)), ?_⟩
  rw [hpq_eq, hqR]
  have habs := GenContFract.abs_sub_convs_le (v := c) (hnt m); have hq_pos := hden_pos m
  calc |c - g.convs m| * (g.dens m) ^ 2
      ≤ (1 / (g.dens m * g.dens (m + 1))) * (g.dens m) ^ 2 := by gcongr
    _ = g.dens m / g.dens (m + 1) := by field_simp [hq_pos.ne']
    _ ≤ 2 / 3 := hm_ratio

end DiophantineApproximation

section FlowParallelogram

/-- Flow-aligned parallelogram coordinate map $\Phi_c(v, s) = (s \bmod 1, v + c s \bmod 1)$ on
`UnitAddTorus (Fin 2)`. -/
noncomputable def torusParallelogramMap (c : ℝ) (v s : ℝ) : UnitAddTorus (Fin 2) :=
  ![(s : UnitAddCircle), ((v + c * s : ℝ) : UnitAddCircle)]

/-- Definitional expansion of `torusParallelogramMap`. -/
theorem torusParallelogramMap_def (c v s : ℝ) :
    torusParallelogramMap c v s = ![(s : UnitAddCircle), ((v + c * s : ℝ) : UnitAddCircle)] := by
  unfold torusParallelogramMap; rfl

/-- First coordinate evaluation of `torusParallelogramMap`. -/
@[simp]
theorem torusParallelogramMap_apply_zero (c v s : ℝ) :
    torusParallelogramMap c v s 0 = (s : UnitAddCircle) := by
  rw [torusParallelogramMap_def]; rfl

/-- Second coordinate evaluation of `torusParallelogramMap`. -/
@[simp]
theorem torusParallelogramMap_apply_one (c v s : ℝ) :
    torusParallelogramMap c v s 1 = ((v + c * s : ℝ) : UnitAddCircle) := by
  rw [torusParallelogramMap_def]; rfl

/-- Equivariance of `torusParallelogramMap` under the linear torus winding flow: advancing time
by $t \in \mathbb{R}$ translates the longitudinal coordinate $s \mapsto s + t$. -/
theorem torusParallelogramMap_vadd (c t v s : ℝ) :
    torusWindingFlow c t (torusParallelogramMap c v s) = torusParallelogramMap c v (s + t) := by
  ext i; fin_cases i
  · simp [torusWindingFlow_apply, add_comm]
  · simp only [Fin.mk_one, torusWindingFlow_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      torusParallelogramMap_apply_one, ← AddCircle.coe_add]
    congr 1; ring

/-- Joint continuity of `torusParallelogramMap c` on `ℝ × ℝ`. -/
theorem continuous_torusParallelogramMap (c : ℝ) :
    Continuous (Function.uncurry (torusParallelogramMap c)) := by
  rw [show Function.uncurry (torusParallelogramMap c) =
      fun p : ℝ × ℝ ↦ ![(p.2 : UnitAddCircle), ((p.1 + c * p.2 : ℝ) : UnitAddCircle)] by
    ext ⟨v, s⟩ i; fin_cases i <;> simp]
  refine continuous_pi fun i ↦ ?_; fin_cases i
  · exact (AddCircle.continuous_mk' 1).comp continuous_snd
  · exact (AddCircle.continuous_mk' 1).comp
      (continuous_fst.add (continuous_const.mul continuous_snd))

private lemma unitAddCircle_coe_eq_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ k : ℤ, x - y = (k : ℝ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢; linarith⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; linarith⟩⟩

/-- Injectivity of `torusParallelogramMap c` on the half-open flow parallelogram
$[0, W) \times [0, q)$ when $W = (1 - \beta)/q$ and $|c - p/q| q^2 = \beta \in (0, 1)$ with
$\gcd(p, q) = 1$. -/
theorem torusParallelogramMap_injOn {c : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) {β W : ℝ} (hβ_lt : β < 1)
    (happrox : |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 = β)
    (hW : W = (1 - β) / (q : ℝ)) :
    Set.InjOn (Function.uncurry (torusParallelogramMap c)) (Ico 0 W ×ˢ Ico 0 (q : ℝ)) := by
  rintro ⟨v₁, s₁⟩ ⟨hv₁, hs₁⟩ ⟨v₂, s₂⟩ ⟨hv₂, hs₂⟩ heq
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨k, hs_diff⟩ := (unitAddCircle_coe_eq_iff s₁ s₂).mp (congrFun heq 0)
  obtain ⟨m, hm_diff⟩ :=
    (unitAddCircle_coe_eq_iff (v₁ + c * s₁) (v₂ + c * s₂)).mp (congrFun heq 1)
  have hv_diff : (v₁ - v₂) + c * (k : ℝ) = (m : ℝ) := by linear_combination hm_diff - c * hs_diff
  have hcomb : (((q : ℤ) * m - p * k : ℤ) : ℝ) =
      (q : ℝ) * (v₁ - v₂) + (q : ℝ) * (c - (p : ℝ) / (q : ℝ)) * (k : ℝ) := by
    push_cast; rw [← hv_diff]; field_simp [hqR.ne']; ring
  have hv_abs : |v₁ - v₂| < W := abs_lt.mpr ⟨by linarith [hv₁.1, hv₂.2], by linarith [hv₁.2, hv₂.1]⟩
  have hk_abs : |(k : ℝ)| ≤ (q : ℝ) := by
    rw [← hs_diff, abs_le]; exact ⟨by linarith [hs₁.1, hs₂.2], by linarith [hs₁.2, hs₂.1]⟩
  have hqW : (q : ℝ) * W = 1 - β := by rw [hW]; field_simp [hqR.ne']
  have hlt1 : |(((q : ℤ) * m - p * k : ℤ) : ℝ)| < (1 : ℝ) := by
    calc |(((q : ℤ) * m - p * k : ℤ) : ℝ)|
        = |(q : ℝ) * (v₁ - v₂) + (q : ℝ) * (c - (p : ℝ) / (q : ℝ)) * (k : ℝ)| := by rw [hcomb]
      _ ≤ (q : ℝ) * |v₁ - v₂| + (q : ℝ) * |c - (p : ℝ) / (q : ℝ)| * |(k : ℝ)| := by
          simpa only [abs_mul, abs_of_pos hqR] using
            abs_add_le ((q : ℝ) * (v₁ - v₂)) ((q : ℝ) * (c - (p : ℝ) / (q : ℝ)) * (k : ℝ))
      _ < (q : ℝ) * W + |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 := by
          have h1' : (q : ℝ) * |v₁ - v₂| < (q : ℝ) * W := mul_lt_mul_of_pos_left hv_abs hqR
          have h2' : (q : ℝ) * |c - (p : ℝ) / (q : ℝ)| * |(k : ℝ)| ≤
              |c - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_left hk_abs (by positivity)).trans_eq (by ring)
          linarith
      _ = 1 := by linarith
  have hqm_eq : (q : ℤ) * m = p * k := by
    obtain ⟨h1', h2'⟩ := abs_lt.mp (by exact_mod_cast hlt1 : |(q : ℤ) * m - p * k| < 1); omega
  have hq_dvd_k : (q : ℤ) ∣ k :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.dvd_of_dvd_mul_left ⟨m, hqm_eq.symm⟩
  have hk_lt_q : |k| < (q : ℤ) := by
    exact_mod_cast (by rw [← hs_diff, abs_lt]; exact ⟨by linarith [hs₁.1, hs₂.2],
      by linarith [hs₁.2, hs₂.1]⟩ : |(k : ℝ)| < (q : ℝ))
  have hk_zero : k = 0 := by
    by_contra hk0
    have hq_dvd_abs : (q : ℤ) ∣ |k| := by
      rcases le_total 0 k with hk | hk
      · rwa [abs_of_nonneg hk]
      · rw [abs_of_nonpos hk]; exact dvd_neg.mpr hq_dvd_k
    linarith [Int.le_of_dvd (abs_pos.mpr hk0) hq_dvd_abs, abs_lt.mp hk_lt_q]
  have hm_zero : m = 0 := by
    rw [hk_zero, mul_zero] at hqm_eq
    exact (mul_eq_zero.mp hqm_eq).resolve_left (Int.natCast_ne_zero.mpr hq.ne')
  ext <;> dsimp only
  · rw [hk_zero, hm_zero, Int.cast_zero] at hv_diff; linarith
  · rw [hk_zero, Int.cast_zero] at hs_diff; linarith

private lemma measurePreserving_prod_add_right (a b : ℝ) :
    MeasurePreserving (fun xy : ℝ × ℝ ↦ (xy.1 + a, xy.2 + b)) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact (measurePreserving_add_right volume a).prod (measurePreserving_add_right volume b)

/-- Change-of-variables integration formula along `torusParallelogramMap c`: for any continuous
observable $g : \mathrm{UnitAddTorus}(\mathrm{Fin}\,2) \to \mathbb{R}$ supported inside the
embedded open parallelogram $\Phi_c((0, W) \times (0, q))$,
$$
  \int_{\mathrm{UnitAddTorus}(\mathrm{Fin}\,2)} g(z)\,\mathrm{d}z
  = \int_0^W \int_0^q g(\Phi_c(v, s))\,\mathrm{d}s\,\mathrm{d}v.
$$ -/
theorem integral_torusParallelogramMap {c W : ℝ} (hW_pos : 0 < W) {q : ℕ} (hq : 0 < q)
    (hinj : Set.InjOn (Function.uncurry (torusParallelogramMap c))
      (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)))
    {g : UnitAddTorus (Fin 2) → ℝ} (hg : Continuous g)
    (hsupp : ∀ z : UnitAddTorus (Fin 2),
      z ∉ Function.uncurry (torusParallelogramMap c) '' (Ioo 0 W ×ˢ Ioo 0 (q : ℝ)) →
        g z = 0) :
    ∫ z : UnitAddTorus (Fin 2), g z =
      ∫ v in (0 : ℝ)..W, ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let R : Set (ℝ × ℝ) := Ioo 0 W ×ˢ Ioo 0 (q : ℝ)
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  let Φ : ℝ × ℝ → UnitAddTorus (Fin 2) := Function.uncurry (torusParallelogramMap c)
  obtain ⟨C₀, hC₀⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg.continuousOn
  let C : ℝ := max C₀ 0; have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hg_bdd : ∀ z : UnitAddTorus (Fin 2), ‖g z‖ ≤ C := fun z ↦
    (hC₀ z (mem_univ z)).trans (le_max_left C₀ 0)
  have hprod_lt : ∀ {a₁ b₁ a₂ b₂ : ℝ}, volume (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) < ⊤ := fun {a₁ b₁ a₂ b₂} ↦ by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let H : ℝ × ℝ → ℝ := R.indicator fun p ↦ g (Φ p)
  have hH_meas : Measurable H :=
    (hg.comp (continuous_torusParallelogramMap c)).measurable.indicator hR_meas
  have hH_int : Integrable H volume := by
    refine Integrable.mono'
      ((integrableOn_const (C := C) (hs := hprod_lt.ne)).integrable_indicator hR_meas)
      hH_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ R
    · rw [show H p = g (Φ p) from indicator_of_mem hp _, indicator_of_mem hp]; exact hg_bdd (Φ p)
    · rw [show H p = 0 from indicator_of_notMem hp _, indicator_of_notMem hp]; simp
  have hH_fubini : ∫ p : ℝ × ℝ, H p =
      ∫ v in (0 : ℝ)..W, ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s) := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.integral_prod H (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
    have hinner : (fun v : ℝ ↦ ∫ s : ℝ, H (v, s)) =
        (Ioo 0 W).indicator fun v ↦ ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s) := by
      ext v; by_cases hv : v ∈ Ioo 0 W
      · have hslice : (fun s : ℝ ↦ H (v, s)) =
            (Ioo 0 (q : ℝ)).indicator fun s ↦ g (torusParallelogramMap c v s) := by
          ext s; by_cases hs : s ∈ Ioo 0 (q : ℝ) <;> simp [H, R, hv, hs, Φ]
        rw [hslice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hqR.le, indicator_of_mem hv]
      · have hslice : (fun s : ℝ ↦ H (v, s)) = 0 := by ext s; simp [H, R, hv]
        simp [hslice, indicator_of_notMem hv]
    rw [hinner, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hW_pos.le]
  let F : ℝ × ℝ → ℝ := fun xy ↦ H (xy.2 - c * xy.1, xy.1)
  have hF_meas : Measurable F :=
    hH_meas.comp ((measurable_snd.sub (measurable_const.mul measurable_fst)).prodMk measurable_fst)
  let B_outer : Set (ℝ × ℝ) := Ioo 0 (q : ℝ) ×ˢ Ioo (-|c| * (q : ℝ)) (W + |c| * (q : ℝ))
  have hF_supp_outer : ∀ xy : ℝ × ℝ, xy ∉ B_outer → F xy = 0 := fun xy hxy ↦ by
    by_contra hne
    have hmem : (xy.2 - c * xy.1, xy.1) ∈ R := by
      by_contra hnotR; exact hne (indicator_of_notMem hnotR _)
    rcases hmem with ⟨hv_mem, hx_mem⟩; rw [mem_Ioo] at hv_mem hx_mem
    have habs : |c * xy.1| ≤ |c| * (q : ℝ) := by
      rw [abs_mul, abs_of_pos hx_mem.1]; exact mul_le_mul_of_nonneg_left hx_mem.2.le (abs_nonneg c)
    exact hxy ⟨hx_mem, by linarith [(abs_le.mp habs).1, hv_mem.1],
      by linarith [(abs_le.mp habs).2, hv_mem.2]⟩
  have hF_int : Integrable F volume := by
    refine Integrable.mono'
      ((integrableOn_const (C := C) (hs := hprod_lt.ne)).integrable_indicator
        (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet B_outer))
      hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun xy ↦ ?_)
    by_cases hxy : xy ∈ B_outer
    · rw [Real.norm_eq_abs, indicator_of_mem hxy]
      by_cases hmem : (xy.2 - c * xy.1, xy.1) ∈ R
      · rw [show F xy = g (Φ (xy.2 - c * xy.1, xy.1)) from indicator_of_mem hmem _]
        exact hg_bdd (Φ (xy.2 - c * xy.1, xy.1))
      · rw [show F xy = 0 from indicator_of_notMem hmem _, abs_zero]; exact hC_nonneg
    · rw [hF_supp_outer xy hxy, indicator_of_notMem hxy, norm_zero]
  have hF_eq_H : ∫ xy : ℝ × ℝ, F xy = ∫ p : ℝ × ℝ, H p := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.integral_prod F (by rwa [← Measure.volume_eq_prod ℝ ℝ]),
      MeasureTheory.integral_prod H (by rwa [← Measure.volume_eq_prod ℝ ℝ]),
      MeasureTheory.integral_integral_swap (f := fun v s ↦ H (v, s))
        (by rwa [← Measure.volume_eq_prod ℝ ℝ])]
    congr 1 with s; exact integral_sub_right_eq_self (fun v : ℝ ↦ H (v, s)) (c * s)
  let K_box : Finset ℤ := Finset.Icc (-1 : ℤ) (⌈(q : ℝ)⌉ + 1)
  let M_box : Finset ℤ := Finset.Icc (⌊-|c| * (q : ℝ)⌋ - 2) (⌈W + |c| * (q : ℝ)⌉ + 2)
  let boxes : Finset (ℤ × ℤ) := K_box ×ˢ M_box
  let unitBox : ℤ × ℤ → Set (ℝ × ℝ) := fun km ↦
    Ioc (km.1 : ℝ) ((km.1 : ℝ) + 1) ×ˢ Ioc (km.2 : ℝ) ((km.2 : ℝ) + 1)
  have hunitBox_meas : ∀ km : ℤ × ℤ, MeasurableSet (unitBox km) := fun _ ↦
    measurableSet_Ioc.prod measurableSet_Ioc
  have hunitBox_disj : (boxes : Set (ℤ × ℤ)).PairwiseDisjoint unitBox := by
    rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    dsimp only [unitBox, mem_prod, mem_Ioc] at hx₁ hy₁ hx₂ hy₂
    exact hne (Prod.ext
      (by have : k₁ < k₂ + 1 := by exact_mod_cast hx₁.1.trans_le hx₂.2
          have : k₂ < k₁ + 1 := by exact_mod_cast hx₂.1.trans_le hx₁.2
          omega)
      (by have : m₁ < m₂ + 1 := by exact_mod_cast hy₁.1.trans_le hy₂.2
          have : m₂ < m₁ + 1 := by exact_mod_cast hy₂.1.trans_le hy₁.2
          omega))
  have hF_supp_boxes : ∀ xy : ℝ × ℝ, xy ∉ ⋃ km ∈ boxes, unitBox km → F xy = 0 := fun xy hnot ↦ by
    by_contra hne
    have hxyB : xy ∈ B_outer := by by_contra hnotB; exact hne (hF_supp_outer xy hnotB)
    let k : ℤ := ⌈xy.1⌉ - 1; let m : ℤ := ⌈xy.2⌉ - 1
    have hk_mem : k ∈ K_box := Finset.mem_Icc.mpr
      ⟨by have := Int.ceil_nonneg hxyB.1.1.le; dsimp only [k]; omega,
       by have := Int.ceil_mono hxyB.1.2.le; dsimp only [k]; omega⟩
    have hm_mem : m ∈ M_box := Finset.mem_Icc.mpr
      ⟨by have := Int.floor_mono hxyB.2.1.le; have := Int.floor_le_ceil xy.2
          dsimp only [m]; omega,
       by have := Int.ceil_mono hxyB.2.2.le; dsimp only [m]; omega⟩
    exact hnot (Set.mem_biUnion (Finset.mem_product.mpr ⟨hk_mem, hm_mem⟩)
      (show xy ∈ unitBox (k, m) from
        ⟨⟨by dsimp only [k]; push_cast; linarith [Int.ceil_lt_add_one xy.1],
          by dsimp only [k]; push_cast; linarith [Int.le_ceil xy.1]⟩,
         ⟨by dsimp only [m]; push_cast; linarith [Int.ceil_lt_add_one xy.2],
          by dsimp only [m]; push_cast; linarith [Int.le_ceil xy.2]⟩⟩))
  let I01 : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hI01_meas : MeasurableSet I01 := measurableSet_Ioc.prod measurableSet_Ioc
  have hshift_box : ∀ km : ℤ × ℤ,
      ∫ xy in unitBox km, F xy = ∫ xy in I01, F (xy.1 + (km.1 : ℝ), xy.2 + (km.2 : ℝ)) := by
    intro ⟨k, m⟩
    rw [← integral_indicator (hunitBox_meas (k, m)), ← integral_indicator hI01_meas,
      ← (measurePreserving_prod_add_right k m).integral_comp
        (Homeomorph.addRight ((k : ℝ), (m : ℝ))).measurableEmbedding
        (fun xy : ℝ × ℝ ↦ (unitBox (k, m)).indicator F xy)]
    congr 1 with ⟨x, y⟩; by_cases hmem : (x, y) ∈ I01
    · simp [hmem, show (x + (k : ℝ), y + (m : ℝ)) ∈ unitBox (k, m) from
        ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩,
         ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩]
    · simp [hmem, show (x + (k : ℝ), y + (m : ℝ)) ∉ unitBox (k, m) from fun hm ↦
        hmem ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩,
              ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩⟩]
  have htiling_pointwise : ∀ xy ∈ I01,
      ∑ km ∈ boxes, F (xy.1 + (km.1 : ℝ), xy.2 + (km.2 : ℝ)) =
        g ![(xy.1 : UnitAddCircle), (xy.2 : UnitAddCircle)] := fun ⟨x, y⟩ hxy ↦ by
    let z : UnitAddTorus (Fin 2) := ![(x : UnitAddCircle), (y : UnitAddCircle)]
    by_cases hz : z ∈ Φ '' R
    · obtain ⟨⟨v₀, s₀⟩, hvs₀, hΦ_eq⟩ := hz
      obtain ⟨k₀, hk₀⟩ := (unitAddCircle_coe_eq_iff s₀ x).mp (congrFun hΦ_eq 0)
      obtain ⟨m₀, hm₀⟩ := (unitAddCircle_coe_eq_iff (v₀ + c * s₀) y).mp (congrFun hΦ_eq 1)
      have hs₀_eq : x + (k₀ : ℝ) = s₀ := by linarith
      have hv₀_eq : (y + (m₀ : ℝ)) - c * (x + (k₀ : ℝ)) = v₀ := by rw [hs₀_eq]; linarith
      have hk₀_mem : k₀ ∈ K_box := Finset.mem_Icc.mpr
        ⟨by exact_mod_cast (show (-1 : ℝ) < (k₀ : ℝ) by linarith [hxy.1.2, hvs₀.2.1, hs₀_eq]).le,
         by have hle : (k₀ : ℝ) ≤ (q : ℝ) := by linarith [hxy.1.1, hvs₀.2.2, hs₀_eq]
            have := Int.cast_le.mp (hle.trans (Int.le_ceil _)); omega⟩
      have hm₀_mem : m₀ ∈ M_box := by
        have habs : |c * s₀| ≤ |c| * (q : ℝ) := by
          rw [abs_mul, abs_of_pos hvs₀.2.1]
          exact mul_le_mul_of_nonneg_left hvs₀.2.2.le (abs_nonneg c)
        have hfl := Int.floor_mono
          (show -|c| * (q : ℝ) ≤ y + (m₀ : ℝ) by linarith [(abs_le.mp habs).1, hvs₀.1.1, hm₀])
        have hce := Int.ceil_mono
          (show y + (m₀ : ℝ) ≤ W + |c| * (q : ℝ) by linarith [(abs_le.mp habs).2, hvs₀.1.2, hm₀])
        rw [Int.floor_add_intCast] at hfl; rw [Int.ceil_add_intCast] at hce
        have : ⌊y⌋ ≤ (1 : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith [hxy.2.2])
        have : (0 : ℤ) ≤ ⌈y⌉ := Int.ceil_nonneg hxy.2.1.le
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (k₀, m₀)]
      · have hmemR : ((y + (m₀ : ℝ)) - c * (x + (k₀ : ℝ)), x + (k₀ : ℝ)) ∈ R := by
          rw [hv₀_eq, hs₀_eq]; exact hvs₀
        dsimp only [F, H]; rw [indicator_of_mem hmemR, hv₀_eq, hs₀_eq, hΦ_eq]
      · rintro ⟨k, m⟩ _ hne; by_contra hF_ne
        have hmemR : ((y + (m : ℝ)) - c * (x + (k : ℝ)), x + (k : ℝ)) ∈ R := by
          by_contra hnotR; exact hF_ne (indicator_of_notMem hnotR _)
        have hp_eq := hinj hmemR hvs₀ ((by ext i; fin_cases i <;> simp [Φ, z] :
          Φ ((y + (m : ℝ)) - c * (x + (k : ℝ)), x + (k : ℝ)) = z).trans hΦ_eq.symm)
        have hk_eq : k = k₀ :=
          Int.cast_inj.mp (add_left_cancel ((congrArg Prod.snd hp_eq).trans hs₀_eq.symm))
        have hv_eq := (congrArg Prod.fst hp_eq).trans hv₀_eq.symm; rw [hk_eq] at hv_eq
        exact hne (Prod.ext hk_eq (Int.cast_inj.mp (by linarith : (m : ℝ) = (m₀ : ℝ))))
      · intro hnotMem; exact (hnotMem (Finset.mem_product.mpr ⟨hk₀_mem, hm₀_mem⟩)).elim
    · rw [hsupp z hz]; refine Finset.sum_eq_zero fun ⟨k, m⟩ _ ↦ ?_; by_contra hF_ne
      have hmemR : ((y + (m : ℝ)) - c * (x + (k : ℝ)), x + (k : ℝ)) ∈ R := by
        by_contra hnotR; exact hF_ne (indicator_of_notMem hnotR _)
      exact hz ⟨_, hmemR, by ext i; fin_cases i <;> simp [Φ, z]⟩
  have htorus_eq : ∫ z : UnitAddTorus (Fin 2), g z =
      ∫ xy : ℝ × ℝ in I01, g ![(xy.1 : UnitAddCircle), (xy.2 : UnitAddCircle)] := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    refine (UnitAddTorus.integral_preimage g (0 : Fin 2 → ℝ)).trans ?_
    have hpre : (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)) ⁻¹'
        {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : Fin 2 → ℝ) i + 1)} = I01 := by
      ext ⟨x, y⟩; simp only [mem_preimage, Set.mem_ofPred_eq, Pi.zero_apply, zero_add]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hx, hy⟩ i ↦ by fin_cases i <;> assumption⟩
    have hmp_eq :
        ∫ x : Fin 2 → ℝ in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : Fin 2 → ℝ) i + 1)},
          g (fun i ↦ (x i : UnitAddCircle)) =
        ∫ xy : ℝ × ℝ in I01,
          g (fun i ↦ ((MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)) xy i :
            UnitAddCircle)) := by
      rw [← hpre]
      exact ((MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
        (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)
        (fun x : Fin 2 → ℝ ↦ g fun i ↦ (x i : UnitAddCircle))
        {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) ((0 : Fin 2 → ℝ) i + 1)}).symm
    exact hmp_eq.trans (setIntegral_congr_fun hI01_meas fun xy _ ↦ by
      congr 1; ext i; fin_cases i <;> rfl)
  calc ∫ z : UnitAddTorus (Fin 2), g z
      = ∫ xy : ℝ × ℝ in I01, g ![(xy.1 : UnitAddCircle), (xy.2 : UnitAddCircle)] := htorus_eq
    _ = ∫ xy : ℝ × ℝ in I01, ∑ km ∈ boxes, F (xy.1 + (km.1 : ℝ), xy.2 + (km.2 : ℝ)) :=
        setIntegral_congr_fun hI01_meas fun xy hxy ↦ (htiling_pointwise xy hxy).symm
    _ = ∑ km ∈ boxes, ∫ xy : ℝ × ℝ in I01, F (xy.1 + (km.1 : ℝ), xy.2 + (km.2 : ℝ)) :=
        MeasureTheory.integral_finsetSum boxes fun km _ ↦
          (((measurePreserving_prod_add_right km.1 km.2).integrable_comp_emb
            (Homeomorph.addRight ((km.1 : ℝ), (km.2 : ℝ))).measurableEmbedding).mpr
              hF_int).integrableOn
    _ = ∑ km ∈ boxes, ∫ xy in unitBox km, F xy :=
        Finset.sum_congr rfl fun km _ ↦ (hshift_box km).symm
    _ = ∫ xy : ℝ × ℝ, F xy := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp_boxes,
          integral_biUnion_finset boxes (fun km _ ↦ hunitBox_meas km) hunitBox_disj
            (fun km _ ↦ hF_int.integrableOn)]
    _ = ∫ p : ℝ × ℝ, H p := hF_eq_H
    _ = ∫ v in (0 : ℝ)..W, ∫ s in (0 : ℝ)..(q : ℝ), g (torusParallelogramMap c v s) := hH_fubini

end FlowParallelogram

end Papers.arxiv_2601_21404
