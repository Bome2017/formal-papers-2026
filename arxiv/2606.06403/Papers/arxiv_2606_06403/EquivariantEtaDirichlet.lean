module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_06403.CongruenceShells

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Equivariant Eta Dirichlet Series and Deck-Sum Generating Functions (`arXiv:2606.06403`, §5.1–5.2)

This module formalizes the `T²`-equivariant `η` Dirichlet series `η^{T²}_{p,q}(s; u, v)` built
from the bivariate congruence-shell residues `Δ̂_k(p, q; u, v)`, proves the first-differing-shell
separation theorem (`thm:first-differing-shell-T2`) and its two-variable refinement over the
one-variable shadow, establishes the algebraic deck-sum identity for the residual-circle
coefficients `Δ_k(P, q; e^{iδ})`, and derives the exact rational generating function for each deck
summand `1 ≤ j ≤ P - 1`. Holomorphic continuation to `{s : ℂ | -1 < s.re}` and Donnelly-APS
evaluation at `s = 0` live in `Papers.arxiv_2606_06403.ResidualEtaContinuation`.

## Main definitions

* `Papers.arxiv_2606_06403.spinCharEval`, `Papers.arxiv_2606_06403.t2BivarEval`: character
  evaluations on `Circle` and `CoordTorus2 = Circle × Circle`.
* `Papers.arxiv_2606_06403.t2EtaFun`: the `T²`-equivariant `η` Dirichlet series
  `∑' k, (k + 3/2)^{-s} Δ̂_k(p, q; u, v)`.
* `Papers.arxiv_2606_06403.deckCoeff`, `Papers.arxiv_2606_06403.deckList`,
  `Papers.arxiv_2606_06403.deckPoly`: the `j`-th deck-sum coefficient sequence and its rational
  generating function data for `1 ≤ j ≤ P - 1` at residual-circle parameter `δ`.

## Main results

* `Papers.arxiv_2606_06403.first_differing_shell_separates_eta`: first differing shell
  `Δ̂_K` gives leading-term asymptotics along `Re(s) → +∞` (`s : ℂ`) and separates `t2EtaFun`.
* `Papers.arxiv_2606_06403.two_variable_refinement_eta_shadow`,
  `Papers.arxiv_2606_06403.two_variable_refinement_eta_shadow_witness`,
  `Papers.arxiv_2606_06403.example_L75_L76_eta_separation`: two-variable refinement of the
  one-variable shadow (Corollary 5.2), its `L(7, 5)` vs `L(7, 6)` witness at `K = 1`, and
  convergent half-plane `T²`-equivariant `η` separation.
* `Papers.arxiv_2606_06403.sum_deckCoeff_eq_shellCharDiff`: finite Fourier identity
  `∑ j ∈ Ico 1 P, deckCoeff P q δ j k = spinCharEval (Circle.exp δ) (shellCharDiff P q k)`.
* `Papers.arxiv_2606_06403.hasSum_deckCoeff_rational_gf`: exact rational generating function
  for each `1 ≤ j ≤ P - 1`.
-/

public section

namespace Papers.arxiv_2606_06403

open Complex Filter _root_.LaurentPolynomial
open PaperLib PaperLib.LaurentPolynomial
open scoped Topology

/-! ### Character evaluations and quadratic shell bound -/

/-- Complex evaluation of a `Spin(2)` character `R(Spin(2)) = ℤ[u; u⁻¹]` at `u ∈ ℂˣ`. -/
noncomputable def spinEval (u : ℂ) (hu : u ≠ 0) : RSpin →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 u hu)

theorem spinEval_def (u : ℂ) (hu : u ≠ 0) :
    spinEval u hu = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 u hu) := (rfl)

/-- Complex evaluation of a `Spin(2)` character at a unit-circle element `u : Circle`. -/
noncomputable def spinCharEval (u : Circle) : RSpin →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u))

theorem spinCharEval_def (u : Circle) :
    spinCharEval u =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)) :=
  (rfl)

theorem spinEval_circle (u : Circle) :
    spinEval (u : ℂ) (Circle.coe_ne_zero u) = spinCharEval u := by
  rw [spinEval_def, spinCharEval_def]

@[simp]
theorem spinCharEval_T (u : Circle) (m : ℤ) :
    spinCharEval u (LaurentPolynomial.T m) = (u : ℂ) ^ m := by
  rw [spinCharEval_def, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Complex evaluation of a two-variable `T²` character `ℤ[u±¹, v±¹]` at `(u, v) : T²`. -/
noncomputable def t2BivarEval (u v : Circle) : BivariateLaurent ℤ →+* ℂ :=
  LaurentPolynomial.evalTwo (Int.castRingHom ℂ)
    (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)) (Units.mk0 (v : ℂ) (Circle.coe_ne_zero v))

theorem t2BivarEval_def (u v : Circle) :
    t2BivarEval u v =
      LaurentPolynomial.evalTwo (Int.castRingHom ℂ)
        (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u))
        (Units.mk0 (v : ℂ) (Circle.coe_ne_zero v)) := (rfl)

@[simp]
theorem t2BivarEval_monomial (u v : Circle) (l m : ℤ) :
    t2BivarEval u v (LaurentPolynomial.monomial ℤ l m) = (u : ℂ) ^ l * (v : ℂ) ^ m := by
  rw [t2BivarEval_def, LaurentPolynomial.evalTwo_monomial,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0]

/-- Setting `v = 1` in `t2BivarEval` recovers `spinCharEval u (substYOne f)`. -/
theorem t2BivarEval_u_one (u : Circle) (f : BivariateLaurent ℤ) :
    t2BivarEval u 1 f = spinCharEval u (substYOne f) := by
  have hhom : t2BivarEval u 1 = (spinCharEval u).comp substYOne := by
    refine LaurentPolynomial.bivariate_ringHom_ext (fun s ↦ ?_) ?_ ?_
    · simp [t2BivarEval_def, spinCharEval_def]
    · simp [t2BivarEval_def, spinCharEval_def]
    · simp [t2BivarEval_def, spinCharEval_def]
  exact DFunLike.congr_fun hhom f

private theorem polynomial_ne_zero_eval_circle {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ u : Circle, P.eval (u : ℂ) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  let N : ℕ := P.roots.card + 1
  let f : Fin N → ℂ := fun i ↦ (Circle.exp (1 / ((i : ℝ) + 1)) : ℂ)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hcirc : Circle.exp (1 / ((i : ℝ) + 1)) = Circle.exp (1 / ((j : ℝ) + 1)) :=
      Circle.coe_injective hij
    have hmem : ∀ k : Fin N, (1 / ((k : ℝ) + 1)) ∈ Set.Ico 0 (2 * Real.pi) := fun k ↦ by
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith [Real.two_le_pi]
    have harg := Circle.exp_injOn_Ico (by linarith : 2 * Real.pi - 0 ≤ 2 * Real.pi)
      (hmem i) (hmem j) hcirc
    have hinv : (i : ℝ) + 1 = (j : ℝ) + 1 := by simpa using congrArg (· ⁻¹) harg
    have hcast : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := add_right_cancel hinv
    exact Fin.ext (Nat.cast_injective hcast)
  have hsub : (Finset.univ : Finset (Fin N)).image f ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hnone (Circle.exp (1 / ((i : ℝ) + 1)))
  have hcard : N ≤ P.roots.card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ = ((Finset.univ : Finset (Fin N)).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  omega

private theorem laurent_complex_ne_zero_eval_circle {g : LaurentPolynomial ℂ} (hg : g ≠ 0) :
    ∃ u : Circle,
      LaurentPolynomial.eval₂ (RingHom.id ℂ)
        (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)) g ≠ 0 := by
  obtain ⟨n, P, hP_eq⟩ := g.exists_T_pow
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hg
    have hmul : g * LaurentPolynomial.T (n : ℤ) = 0 := by rw [← hP_eq, h0, map_zero]
    rcases mul_eq_zero.mp hmul with hg0 | hT0
    · exact hg0
    · have hc := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff n) hT0
      simp at hc
  obtain ⟨u, hu⟩ := polynomial_ne_zero_eval_circle hP_ne
  refine ⟨u, fun hev ↦ hu ?_⟩
  have h1 : LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)) (Polynomial.toLaurent P) = P.eval (u : ℂ) := by
    rw [LaurentPolynomial.eval₂_toLaurent]; rfl
  rw [hP_eq, map_mul, hev, zero_mul] at h1
  exact h1.symm

/-- A nonzero bivariate Laurent polynomial over `ℤ` takes a nonzero value at some
`(u, v) ∈ T²`. -/
theorem t2BivarEval_ne_zero_of_ne_zero {f : BivariateLaurent ℤ} (hf : f ≠ 0) :
    ∃ u v : Circle, t2BivarEval u v f ≠ 0 := by
  have hex : ∃ m : ℤ, f.coeff m ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hf (LaurentPolynomial.ext hnone)
  obtain ⟨m, hm⟩ := hex
  let g₀ : LaurentPolynomial ℂ := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ) (f.coeff m)
  have hg₀ : g₀ ≠ 0 := by
    intro h0
    apply hm
    refine LaurentPolynomial.ext fun l ↦ ?_
    have hc := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff l) h0
    rw [AddMonoidAlgebra.coeff_mapRingHom] at hc
    exact Int.cast_eq_zero.mp hc
  obtain ⟨u, hu⟩ := laurent_complex_ne_zero_eval_circle hg₀
  let uUnit : ℂˣ := Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)
  let φ : LaurentPolynomial ℤ →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) uUnit
  have hu' : φ (f.coeff m) ≠ 0 := by
    have heq : LaurentPolynomial.eval₂ (RingHom.id ℂ) uUnit g₀ = φ (f.coeff m) := by
      dsimp only [g₀, φ]; rw [LaurentPolynomial.eval₂_mapRingHom]; rfl
    rwa [← heq]
  let h : LaurentPolynomial ℂ := AddMonoidAlgebra.mapRingHom ℤ φ f
  have hh : h ≠ 0 := by
    intro h0
    apply hu'
    have hc := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff m) h0
    rwa [AddMonoidAlgebra.coeff_mapRingHom] at hc
  obtain ⟨v, hv⟩ := laurent_complex_ne_zero_eval_circle hh
  refine ⟨u, v, ?_⟩
  have hcomp : t2BivarEval u v f =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (v : ℂ) (Circle.coe_ne_zero v)) h := by
    dsimp only [h]
    rw [LaurentPolynomial.eval₂_mapRingHom, RingHom.id_comp, t2BivarEval_def,
      LaurentPolynomial.evalTwo_def]
  rwa [hcomp]

private theorem card_oddBox_le (k : ℕ) : (oddBox k).card ≤ 16 * (k + 1) ^ 2 := by
  let b : ℤ := 2 * (k : ℤ) + 1
  have hsub : oddBox k ⊆ Finset.Icc (-b) b ×ˢ Finset.Icc (-b) b := by
    intro a ha
    rw [mem_oddBox] at ha
    simp only [Finset.mem_product, Finset.mem_Icc, b]
    exact ⟨⟨ha.1, ha.2.1⟩, ⟨ha.2.2.1, ha.2.2.2⟩⟩
  have hside : (b + 1 - -b).toNat ≤ 4 * (k + 1) := by dsimp only [b]; omega
  calc (oddBox k).card
      ≤ (Finset.Icc (-b) b ×ˢ Finset.Icc (-b) b).card := Finset.card_le_card hsub
    _ = (b + 1 - -b).toNat * (b + 1 - -b).toNat := by
        rw [Finset.card_product, Int.card_Icc]
    _ ≤ (4 * (k + 1)) * (4 * (k + 1)) := Nat.mul_le_mul hside hside
    _ = 16 * (k + 1) ^ 2 := by ring

private theorem card_shell_union_le (k : ℕ) (S : ℕ → Finset (ℤ × ℤ))
    (hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint S)
    (hsub : ∀ r ∈ Finset.range (k + 1), S r ⊆ oddBox k) :
    ∑ r ∈ Finset.range (k + 1), (S r).card ≤ 16 * (k + 1) ^ 2 := by
  rw [← Finset.card_biUnion hdisj]
  have hall : (Finset.range (k + 1)).biUnion S ⊆ oddBox k := by
    intro a ha
    obtain ⟨r, hr, har⟩ := Finset.mem_biUnion.mp ha
    exact hsub r hr har
  exact (Finset.card_le_card hall).trans (card_oddBox_le k)

/-- The total number of positive-parity lattice points through shell `k` is bounded by
`16 * (k + 1) ^ 2`. -/
theorem card_posParityShell_sum_le (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (posParityShell p q k r).card ≤ 16 * (k + 1) ^ 2 := by
  refine card_shell_union_le k (posParityShell p q k) (fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_)
    (fun r _ a ha ↦ ?_)
  · rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [mem_posParityShell] at ha₁ ha₂
    omega
  · rw [mem_posParityShell] at ha
    exact mem_oddBox_of_spinOneNorm ha.1 ha.2.1 ha.2.2.2.1

/-- The total number of negative-parity lattice points through shell `k` is bounded by
`16 * (k + 1) ^ 2`. -/
theorem card_negParityShell_sum_le (p : ℕ) (q : (ZMod p)ˣ) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (negParityShell p q k r).card ≤ 16 * (k + 1) ^ 2 := by
  refine card_shell_union_le k (negParityShell p q k) (fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_)
    (fun r _ a ha ↦ ?_)
  · rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [mem_negParityShell] at ha₁ ha₂
    omega
  · rw [mem_negParityShell] at ha
    exact mem_oddBox_of_spinOneNorm ha.1 ha.2.1 ha.2.2.2.1

private theorem norm_bivar_shell_sum_le (u v : Circle) (k : ℕ) (S : ℕ → Finset (ℤ × ℤ))
    (hcard : ∑ r ∈ Finset.range (k + 1), (S r).card ≤ 16 * (k + 1) ^ 2) :
    ‖t2BivarEval u v
        (∑ r ∈ Finset.range (k + 1), ∑ a ∈ S r, LaurentPolynomial.monomial ℤ a.1 a.2)‖ ≤
      16 * ((k : ℝ) + 1) ^ 2 := by
  have hnorm_mon : ∀ a : ℤ × ℤ,
      ‖t2BivarEval u v (LaurentPolynomial.monomial ℤ a.1 a.2)‖ = 1 := fun a ↦ by
    rw [t2BivarEval_monomial, norm_mul, norm_zpow, norm_zpow, Circle.norm_coe, Circle.norm_coe,
      one_zpow, one_zpow, mul_one]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range (k + 1),
      ‖t2BivarEval u v (∑ a ∈ S r, LaurentPolynomial.monomial ℤ a.1 a.2)‖ ≤
        ((S r).card : ℝ) := fun r _ ↦ by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp
  refine (Finset.sum_le_sum hterm).trans ?_
  exact_mod_cast hcard

/-- Uniform `O(k²)` norm bound for `t2BivarEval u v (bivarShellCharDiff p q k)`. -/
theorem norm_t2BivarEval_bivarShellCharDiff_le (p : ℕ) (q : (ZMod p)ˣ) (u v : Circle) (k : ℕ) :
    ‖t2BivarEval u v (bivarShellCharDiff p q k)‖ ≤ 32 * ((k : ℝ) + 1) ^ 2 := by
  have hpos : ‖t2BivarEval u v (bivarShellCharPos p q k)‖ ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
    rw [bivarShellCharPos_def]
    exact norm_bivar_shell_sum_le u v k _ (card_posParityShell_sum_le p q k)
  have hneg : ‖t2BivarEval u v (bivarShellCharNeg p q k)‖ ≤ 16 * ((k : ℝ) + 1) ^ 2 := by
    rw [bivarShellCharNeg_def]
    exact norm_bivar_shell_sum_le u v k _ (card_negParityShell_sum_le p q k)
  rw [bivarShellCharDiff_def, map_sub]
  calc ‖t2BivarEval u v (bivarShellCharPos p q k) - t2BivarEval u v (bivarShellCharNeg p q k)‖
      ≤ ‖t2BivarEval u v (bivarShellCharPos p q k)‖ +
          ‖t2BivarEval u v (bivarShellCharNeg p q k)‖ := norm_sub_le _ _
    _ ≤ 16 * ((k : ℝ) + 1) ^ 2 + 16 * ((k : ℝ) + 1) ^ 2 := add_le_add hpos hneg
    _ = 32 * ((k : ℝ) + 1) ^ 2 := by ring

/-- The `T²`-equivariant `η` Dirichlet series
`η^{T²}_{p,q}(s; u, v) = ∑' k, (k + 3/2)^{-s} Δ̂_k(p, q; u, v)`. -/
noncomputable def t2EtaFun (p : ℕ) (q : (ZMod p)ˣ) (u v : Circle) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * t2BivarEval u v (bivarShellCharDiff p q k)

theorem t2EtaFun_def (p : ℕ) (q : (ZMod p)ˣ) (u v : Circle) (s : ℂ) :
    t2EtaFun p q u v s =
      ∑' k : ℕ, ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) *
        t2BivarEval u v (bivarShellCharDiff p q k) := (rfl)

/-- Absolute summability of `t2EtaFun` on the half-plane `{s : ℂ | 3 < s.re}`. -/
theorem summable_t2EtaSeries (p : ℕ) (q : (ZMod p)ˣ) (u v : Circle) {s : ℂ} (hs : 3 < s.re) :
    Summable fun k : ℕ ↦
      ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * t2BivarEval u v (bivarShellCharDiff p q k) := by
  have hp : 1 < s.re - 2 := by linarith
  have hsum_maj : Summable fun k : ℕ ↦ (32 : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (s.re - 2))⁻¹ := by
    have hs1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (s.re - 2))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr hp
    exact ((summable_nat_add_iff 1).mpr hs1).mul_left 32
  refine Summable.of_norm_bounded hsum_maj fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 3 / 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : ((k : ℂ) + (3 / 2 : ℂ)) = (((k : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re]
  have hrpow_le : ((k : ℝ) + 3 / 2) ^ (-s.re) ≤ ((k : ℝ) + 1) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hk1_pos (by linarith) (by linarith)
  have hterm_le :=
    mul_le_mul hrpow_le (norm_t2BivarEval_bivarShellCharDiff_le p q u v k)
      (norm_nonneg _) (Real.rpow_nonneg hk1_pos.le _)
  refine hterm_le.trans_eq ?_
  have h2 : ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ (2 : ℕ) := by norm_cast
  rw [show (32 : ℝ) * ((k : ℝ) + 1) ^ 2 = 32 * ((k : ℝ) + 1) ^ (2 : ℝ) by rw [← h2]]
  calc ((k : ℝ) + 1) ^ (-s.re) * (32 * ((k : ℝ) + 1) ^ (2 : ℝ))
      = 32 * (((k : ℝ) + 1) ^ (-s.re) * ((k : ℝ) + 1) ^ (2 : ℝ)) := by ring
    _ = 32 * ((k : ℝ) + 1) ^ (-s.re + 2) := by rw [← Real.rpow_add hk1_pos]
    _ = 32 * (((k + 1 : ℕ) : ℝ) ^ (s.re - 2))⁻¹ := by
      rw [show -s.re + 2 = -(s.re - 2) by ring, Real.rpow_neg hk1_pos.le]
      push_cast; rfl

theorem hasSum_t2EtaFun (p : ℕ) (q : (ZMod p)ˣ) (u v : Circle) {s : ℂ} (hs : 3 < s.re) :
    HasSum
      (fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * t2BivarEval u v (bivarShellCharDiff p q k))
      (t2EtaFun p q u v s) :=
  (summable_t2EtaSeries p q u v hs).hasSum

/-! ### First-differing-shell separation theorem (§5.1) -/

private theorem norm_cpow_ratio (K M : ℕ) (s : ℂ) :
    ‖((K : ℂ) + (3 / 2 : ℂ)) ^ s * ((M : ℂ) + (3 / 2 : ℂ)) ^ (-s)‖ =
      (((K : ℝ) + 3 / 2) / ((M : ℝ) + 3 / 2)) ^ s.re := by
  have hK_pos : (0 : ℝ) < (K : ℝ) + 3 / 2 := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) + 3 / 2 := by positivity
  have hKc : ((K : ℂ) + (3 / 2 : ℂ)) = (((K : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hMc : ((M : ℂ) + (3 / 2 : ℂ)) = (((M : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, hKc, hMc,
    Complex.norm_cpow_eq_rpow_re_of_pos hK_pos, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos,
    Complex.neg_re, Real.rpow_neg hM_pos.le, ← div_eq_mul_inv,
    ← Real.div_rpow hK_pos.le hM_pos.le]

/-- **Theorem (`thm:first-differing-shell-T2`, First differing shell separates `η` characters).**
If two equivariant data agree on `Δ̂_j` for all `j < K` and differ at `j = K`, then at some
`(u, v) ∈ T²` the difference has leading term `(K + 3/2)^{-s} c_K` (`c_K ≠ 0`) as
`Re(s) → +∞` across `s : ℂ`, and in particular `η^{T²}` separates the two data. -/
theorem first_differing_shell_separates_eta (p₁ p₂ : ℕ) (q₁ : (ZMod p₁)ˣ) (q₂ : (ZMod p₂)ˣ)
    (K : ℕ) (hprev : ∀ j < K, bivarShellCharDiff p₁ q₁ j = bivarShellCharDiff p₂ q₂ j)
    (hdiff : bivarShellCharDiff p₁ q₁ K ≠ bivarShellCharDiff p₂ q₂ K) :
    ∃ u v : Circle, ∃ cK : ℂ,
      cK = t2BivarEval u v (bivarShellCharDiff p₁ q₁ K) -
          t2BivarEval u v (bivarShellCharDiff p₂ q₂ K) ∧
        cK ≠ 0 ∧
        Filter.Tendsto (fun s : ℂ ↦
            ((K : ℂ) + (3 / 2 : ℂ)) ^ s *
              (t2EtaFun p₁ q₁ u v s - t2EtaFun p₂ q₂ u v s))
          (Filter.comap Complex.re Filter.atTop) (𝓝 cK) ∧
        (∃ σ₀ : ℝ, 3 < σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re →
          t2EtaFun p₁ q₁ u v s ≠ t2EtaFun p₂ q₂ u v s) ∧
        t2EtaFun p₁ q₁ ≠ t2EtaFun p₂ q₂ := by
  obtain ⟨u, v, hcK_ne⟩ := t2BivarEval_ne_zero_of_ne_zero (sub_ne_zero.mpr hdiff)
  let d : ℕ → ℂ := fun k ↦
    t2BivarEval u v (bivarShellCharDiff p₁ q₁ k) - t2BivarEval u v (bivarShellCharDiff p₂ q₂ k)
  let cK : ℂ := d K
  have hcK : cK ≠ 0 := by simpa [cK, d, map_sub] using hcK_ne
  let bound : ℕ → ℝ := fun m ↦
    (((K : ℝ) + 3 / 2) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2)) ^ (4 : ℝ) *
      (64 * (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2)
  have hbound_sum : Summable bound := by
    have hs2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hmaj : Summable fun m : ℕ ↦
        (256 * ((K : ℝ) + 3 / 2) ^ (4 : ℝ)) * (((m + (K + 1) : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      ((summable_nat_add_iff (K + 1)).mpr hs2).mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp only [bound]; positivity) (fun m ↦ ?_) hmaj
    dsimp only [bound]
    have hm_pos : (0 : ℝ) < (m + (K + 1) : ℕ) := by positivity
    have hpow4 : ((m + (K + 1) : ℕ) : ℝ) ^ (4 : ℝ) ≤
        (((m + (K + 1) : ℕ) : ℝ) + 3 / 2) ^ (4 : ℝ) :=
      Real.rpow_le_rpow hm_pos.le (by linarith) (by norm_num)
    have hdiv_le : ((K : ℝ) + 3 / 2) ^ (4 : ℝ) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2) ^ (4 : ℝ) ≤
        ((K : ℝ) + 3 / 2) ^ (4 : ℝ) / ((m + (K + 1) : ℕ) : ℝ) ^ (4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4
    have h2 : (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((m + (K + 1) : ℕ) : ℝ) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (m + (K + 1) : ℕ) := by exact_mod_cast Nat.succ_le_of_lt (by omega)
      nlinarith
    rw [Real.div_rpow (by positivity) (by positivity)]
    refine (mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (by positivity) (by positivity)).trans_eq ?_
    have h4 : ((m + (K + 1) : ℕ) : ℝ) ^ (4 : ℝ) =
        ((m + (K + 1) : ℕ) : ℝ) ^ (2 : ℝ) * ((m + (K + 1) : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hsq : ((m + (K + 1) : ℕ) : ℝ) ^ 2 = ((m + (K + 1) : ℕ) : ℝ) ^ (2 : ℝ) := by norm_cast
    rw [hsq, h4]; field_simp; ring
  let tail : ℂ → ℕ → ℂ := fun s m ↦
    ((K : ℂ) + (3 / 2 : ℂ)) ^ s *
      (((m + (K + 1) : ℕ) : ℂ) + (3 / 2 : ℂ)) ^ (-s) * d (m + (K + 1))
  have htail_lim : ∀ m : ℕ,
      Filter.Tendsto (fun s : ℂ ↦ tail s m) (Filter.comap Complex.re Filter.atTop) (𝓝 0) := by
    intro m
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let r : ℝ := ((K : ℝ) + 3 / 2) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_lt : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by positivity)]; push_cast; linarith
    have hnorm_eq : ∀ s : ℂ, ‖tail s m‖ = ‖d (m + (K + 1))‖ * r ^ s.re := fun s ↦ by
      dsimp only [tail, r]
      rw [norm_mul, norm_cpow_ratio K (m + (K + 1)) s, mul_comm]
    simp_rw [hnorm_eq]
    have hr_exp : Filter.Tendsto (fun σ : ℝ ↦ r ^ σ) Filter.atTop (𝓝 0) := by
      have hrew : (fun σ : ℝ ↦ r ^ σ) = fun σ : ℝ ↦ Real.exp (Real.log r * σ) := by
        ext σ; rw [Real.rpow_def_of_pos hr_pos]
      rw [hrew]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (Real.log_neg hr_pos hr_lt) tendsto_id)
    simpa using (hr_exp.comp Filter.tendsto_comap).const_mul ‖d (m + (K + 1))‖
  have htail_dom :
      ∀ᶠ s : ℂ in Filter.comap Complex.re Filter.atTop, ∀ m : ℕ, ‖tail s m‖ ≤ bound m := by
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨4, fun σ hσ s hs m ↦ ?_⟩)
    dsimp only [tail, bound]
    rw [norm_mul, norm_cpow_ratio K (m + (K + 1)) s, hs]
    have hr_le : ((K : ℝ) + 3 / 2) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have hr_pow : (((K : ℝ) + 3 / 2) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2)) ^ σ ≤
        (((K : ℝ) + 3 / 2) / (((m + (K + 1) : ℕ) : ℝ) + 3 / 2)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hr_le hσ
    have hd_le : ‖d (m + (K + 1))‖ ≤ 64 * (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2 := by
      dsimp only [d]
      calc ‖t2BivarEval u v (bivarShellCharDiff p₁ q₁ (m + (K + 1))) -
              t2BivarEval u v (bivarShellCharDiff p₂ q₂ (m + (K + 1)))‖
          ≤ ‖t2BivarEval u v (bivarShellCharDiff p₁ q₁ (m + (K + 1)))‖ +
              ‖t2BivarEval u v (bivarShellCharDiff p₂ q₂ (m + (K + 1)))‖ := norm_sub_le _ _
        _ ≤ 32 * (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2 +
              32 * (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2 :=
            add_le_add (norm_t2BivarEval_bivarShellCharDiff_le p₁ q₁ u v _)
              (norm_t2BivarEval_bivarShellCharDiff_le p₂ q₂ u v _)
        _ = 64 * (((m + (K + 1) : ℕ) : ℝ) + 1) ^ 2 := by ring
    exact mul_le_mul hr_pow hd_le (norm_nonneg _) (by positivity)
  have htsum_tendsto :
      Filter.Tendsto (fun s : ℂ ↦ ∑' m : ℕ, tail s m)
        (Filter.comap Complex.re Filter.atTop) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum htail_lim htail_dom
  have hlead_eq : ∀ᶠ s : ℂ in Filter.comap Complex.re Filter.atTop,
      ((K : ℂ) + (3 / 2 : ℂ)) ^ s *
          (t2EtaFun p₁ q₁ u v s - t2EtaFun p₂ q₂ u v s) =
        cK + ∑' m : ℕ, tail s m := by
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨4, fun σ hσ s hs ↦ ?_⟩)
    have hs_re : 3 < s.re := by linarith
    have hs1 := summable_t2EtaSeries p₁ q₁ u v hs_re
    have hs2 := summable_t2EtaSeries p₂ q₂ u v hs_re
    have hdiff_sum : t2EtaFun p₁ q₁ u v s - t2EtaFun p₂ q₂ u v s =
        ∑' k : ℕ, ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * d k := by
      rw [t2EtaFun_def, t2EtaFun_def, ← (hs1.hasSum.sub hs2.hasSum).tsum_eq]
      exact tsum_congr fun k ↦ by dsimp only [d]; ring
    have hsd : Summable fun k : ℕ ↦ ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * d k :=
      (hs1.sub hs2).congr fun k ↦ by dsimp only [d]; ring
    rw [hdiff_sum, ← hsd.sum_add_tsum_nat_add (K + 1), Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range K, ((k : ℂ) + (3 / 2 : ℂ)) ^ (-s) * d k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [d, hprev k (Finset.mem_range.mp hk)]
    rw [hzero, zero_add, mul_add, ← mul_assoc]
    have hK_ne : ((K : ℂ) + (3 / 2 : ℂ)) ≠ 0 := by
      intro h0; have hr := congrArg Complex.re h0; simp at hr; linarith
    have hK_mul : ((K : ℂ) + (3 / 2 : ℂ)) ^ s * ((K : ℂ) + (3 / 2 : ℂ)) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ hK_ne, add_neg_cancel, Complex.cpow_zero]
    rw [hK_mul, one_mul]
    congr 1
    rw [← (((summable_nat_add_iff (K + 1)).mpr hsd).hasSum.mul_left
      (((K : ℂ) + (3 / 2 : ℂ)) ^ s)).tsum_eq]
    exact tsum_congr fun m ↦ by
      dsimp only [tail]
      rw [add_comm m (K + 1)]
      ring
  have htend : Filter.Tendsto (fun s : ℂ ↦
      ((K : ℂ) + (3 / 2 : ℂ)) ^ s * (t2EtaFun p₁ q₁ u v s - t2EtaFun p₂ q₂ u v s))
      (Filter.comap Complex.re Filter.atTop) (𝓝 cK) := by
    refine Filter.Tendsto.congr' (hlead_eq.mono fun _ h ↦ h.symm) ?_
    simpa using tendsto_const_nhds.add htsum_tendsto
  have h_ev_ne : ∀ᶠ s : ℂ in Filter.comap Complex.re Filter.atTop,
      t2EtaFun p₁ q₁ u v s ≠ t2EtaFun p₂ q₂ u v s := by
    have hball := (Metric.tendsto_nhds.mp htend) ‖cK‖ (norm_pos_iff.mpr hcK)
    refine hball.mono fun s hlt heq ↦ ?_
    rw [heq, sub_self, mul_zero, dist_zero_left] at hlt
    exact lt_irrefl _ hlt
  rw [Filter.eventually_comap] at h_ev_ne
  obtain ⟨σ₀, hσ₀⟩ := Filter.eventually_atTop.mp h_ev_ne
  refine ⟨u, v, cK, rfl, hcK, htend,
    ⟨max σ₀ 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      fun s hs ↦ hσ₀ s.re ((le_max_left _ _).trans hs) s rfl⟩,
    fun hfun ↦ ?_⟩
  exact hσ₀ (max σ₀ 4) (le_max_left _ _) ((max σ₀ 4 : ℝ) : ℂ) (by simp)
    (congrFun (congrFun (congrFun hfun u) v) ((max σ₀ 4 : ℝ) : ℂ))

/-- **Corollary (`§5.1`, Corollary 5.2, Two-variable refinement of the one-variable `η` shadow).**
If the one-variable shadows agree at level `K` (`Δ_K(p₁, q₁) = Δ_K(p₂, q₂)`), while
`Δ̂_K(p₁, q₁) ≠ Δ̂_K(p₂, q₂)`, then the one-variable shell at `v = 1` does not separate the data
at level `K`, whereas `t2EtaFun` separates `(p₁, q₁)` and `(p₂, q₂)` on a convergent half-plane
`{s : ℂ | σ₀ ≤ s.re}` (`3 < σ₀`). -/
theorem two_variable_refinement_eta_shadow (p₁ p₂ : ℕ) (q₁ : (ZMod p₁)ˣ) (q₂ : (ZMod p₂)ˣ)
    (K : ℕ)
    (hshadow : shellCharDiff p₁ q₁ K = shellCharDiff p₂ q₂ K)
    (hdiff : bivarShellCharDiff p₁ q₁ K ≠ bivarShellCharDiff p₂ q₂ K) :
    (∀ u : Circle,
      t2BivarEval u 1 (bivarShellCharDiff p₁ q₁ K) =
        t2BivarEval u 1 (bivarShellCharDiff p₂ q₂ K)) ∧
      (∃ u v : Circle, ∃ σ₀ : ℝ, 3 < σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re →
        t2EtaFun p₁ q₁ u v s ≠ t2EtaFun p₂ q₂ u v s) ∧
      t2EtaFun p₁ q₁ ≠ t2EtaFun p₂ q₂ := by
  classical
  have hex : ∃ k : ℕ, bivarShellCharDiff p₁ q₁ k ≠ bivarShellCharDiff p₂ q₂ k := ⟨K, hdiff⟩
  let K₀ : ℕ := Nat.find hex
  have hprev₀ : ∀ j < K₀, bivarShellCharDiff p₁ q₁ j = bivarShellCharDiff p₂ q₂ j :=
    fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  have hdiff₀ : bivarShellCharDiff p₁ q₁ K₀ ≠ bivarShellCharDiff p₂ q₂ K₀ :=
    Nat.find_spec hex
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [t2BivarEval_u_one, t2BivarEval_u_one,
      bivarShellCharDiff_substYOne, bivarShellCharDiff_substYOne, hshadow]
  · obtain ⟨u, v, _, _, _, _, ⟨σ₀, hσ₀_gt, hσ₀⟩, hsep⟩ :=
      first_differing_shell_separates_eta p₁ p₂ q₁ q₂ K₀ hprev₀ hdiff₀
    exact ⟨⟨u, v, σ₀, hσ₀_gt, hσ₀⟩, hsep⟩

/-- **Non-vacuity witness for `two_variable_refinement_eta_shadow` on `L(7, 5)` vs `L(7, 6)`.**
At level `K = 1` on odd lens spaces `p₁ = p₂ = 7 ≥ 3`, `shellCharDiff 7 q₅ 1 = shellCharDiff 7 q₆ 1`
and `bivarShellCharDiff 7 q₅ 1 ≠ bivarShellCharDiff 7 q₆ 1`, satisfying both the hypotheses and
conclusion of `two_variable_refinement_eta_shadow` (with first differing shell `K₀ = 0`). -/
theorem two_variable_refinement_eta_shadow_witness :
    let q₅ : (ZMod 7)ˣ := ZMod.unitOfCoprime 5 (by decide)
    let q₆ : (ZMod 7)ˣ := ZMod.unitOfCoprime 6 (by decide)
    Odd 7 ∧ 3 ≤ 7 ∧
      shellCharDiff 7 q₅ 1 = shellCharDiff 7 q₆ 1 ∧
      bivarShellCharDiff 7 q₅ 1 ≠ bivarShellCharDiff 7 q₆ 1 ∧
      (∀ u : Circle,
        t2BivarEval u 1 (bivarShellCharDiff 7 q₅ 1) =
          t2BivarEval u 1 (bivarShellCharDiff 7 q₆ 1)) ∧
      (∃ u v : Circle, ∃ σ₀ : ℝ, 3 < σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re →
        t2EtaFun 7 q₅ u v s ≠ t2EtaFun 7 q₆ u v s) ∧
      t2EtaFun 7 q₅ ≠ t2EtaFun 7 q₆ := by
  intro q₅ q₆
  have h2v := example_L75_L76_two_variable
  have hshadow : shellCharDiff 7 q₅ 1 = shellCharDiff 7 q₆ 1 := by
    rw [← bivarShellCharDiff_substYOne 7 q₅ 1, ← bivarShellCharDiff_substYOne 7 q₆ 1]
    exact h2v.2.2.2.1.trans h2v.2.2.2.2.symm
  have hdiff : bivarShellCharDiff 7 q₅ 1 ≠ bivarShellCharDiff 7 q₆ 1 := h2v.2.2.1
  have href := two_variable_refinement_eta_shadow 7 7 q₅ q₆ 1 hshadow hdiff
  exact ⟨by decide, by decide, hshadow, hdiff, href.1, href.2.1, href.2.2⟩

private theorem unit_pairs_of_spinOneNorm_eq_one {a : ℤ × ℤ} (h1 : Odd a.1) (h2 : Odd a.2)
    (hnorm : spinOneNorm a = 1) : (a.1 = 1 ∨ a.1 = -1) ∧ (a.2 = 1 ∨ a.2 = -1) := by
  have ha1 : 1 ≤ a.1.natAbs := Int.natAbs_pos.mpr (by obtain ⟨t, ht⟩ := h1; omega)
  have ha2 : 1 ≤ a.2.natAbs := Int.natAbs_pos.mpr (by obtain ⟨t, ht⟩ := h2; omega)
  have htwo := two_mul_spinOneNorm h1 h2
  rw [hnorm] at htwo
  constructor <;> omega

/-- **Example (`§5.1`, Explicit `T²`-equivariant `η` separation for `L(7, 5)` vs `L(7, 6)`).**
While `Δ₁(7, 5; u) = Δ₁(7, 6; u) = u + u⁻¹` agree at `v = 1` (`example_L75_L76_two_variable`),
their bivariate shell characters already differ at `K = 0` (`Δ̂₀(7, 5) = 0 ≠ Δ̂₀(7, 6)`), so
`t2EtaFun 7 q₅` and `t2EtaFun 7 q₆` separate across a convergent half-plane `{s : ℂ | σ₀ ≤ s.re}`
(`3 < σ₀`). -/
theorem example_L75_L76_eta_separation :
    let q₅ : (ZMod 7)ˣ := ZMod.unitOfCoprime 5 (by decide)
    let q₆ : (ZMod 7)ˣ := ZMod.unitOfCoprime 6 (by decide)
    bivarShellCharDiff 7 q₅ 0 ≠ bivarShellCharDiff 7 q₆ 0 ∧
      (∃ u v : Circle, ∃ σ₀ : ℝ, 3 < σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re →
        t2EtaFun 7 q₅ u v s ≠ t2EtaFun 7 q₆ u v s) ∧
      t2EtaFun 7 q₅ ≠ t2EtaFun 7 q₆ := by
  intro q₅ q₆
  have hcast5 : (q₅ : ZMod 7) = 5 := by simp [q₅, ZMod.coe_unitOfCoprime]
  have hcast6 : (q₆ : ZMod 7) = 6 := by simp [q₆, ZMod.coe_unitOfCoprime]
  have h5p : posParityShell 7 q₅ 0 0 = ∅ := by
    ext ⟨a₁, a₂⟩
    simp only [Finset.notMem_empty, iff_false, mem_posParityShell]
    rintro ⟨h1, h2, hcong, hnorm, _⟩
    rw [hcast5] at hcong
    rcases unit_pairs_of_spinOneNorm_eq_one h1 h2 hnorm with ⟨rfl | rfl, rfl | rfl⟩ <;>
      revert hcong <;> decide
  have h5n : negParityShell 7 q₅ 0 0 = ∅ := by
    ext ⟨a₁, a₂⟩
    simp only [Finset.notMem_empty, iff_false, mem_negParityShell]
    rintro ⟨h1, h2, hcong, hnorm, _⟩
    rw [hcast5] at hcong
    rcases unit_pairs_of_spinOneNorm_eq_one h1 h2 hnorm with ⟨rfl | rfl, rfl | rfl⟩ <;>
      revert hcong <;> decide
  have h6p : posParityShell 7 q₆ 0 0 = ∅ := by
    ext ⟨a₁, a₂⟩
    simp only [Finset.notMem_empty, iff_false, mem_posParityShell]
    rintro ⟨h1, h2, hcong, hnorm, hpar⟩
    rw [hcast6] at hcong
    rcases unit_pairs_of_spinOneNorm_eq_one h1 h2 hnorm with ⟨rfl | rfl, rfl | rfl⟩
    · rw [signParity_def] at hpar; simp at hpar
    · revert hcong; decide
    · revert hcong; decide
    · rw [signParity_def] at hpar; simp at hpar
  have h6n : negParityShell 7 q₆ 0 0 = {(-1, -1), (1, 1)} := by
    ext ⟨a₁, a₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, mem_negParityShell]
    constructor
    · rintro ⟨h1, h2, hcong, hnorm, _⟩
      rw [hcast6] at hcong
      rcases unit_pairs_of_spinOneNorm_eq_one h1 h2 hnorm with ⟨rfl | rfl, rfl | rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · revert hcong; decide
      · revert hcong; decide
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨by decide, by decide, ?_, by rw [spinOneNorm_def]; decide,
          by rw [signParity_def]; simp⟩
        rw [hcast6]; decide
      · refine ⟨by decide, by decide, ?_, by rw [spinOneNorm_def]; decide,
          by rw [signParity_def]; simp⟩
        rw [hcast6]; decide
  have h5 : bivarShellCharDiff 7 q₅ 0 = 0 := by
    rw [bivarShellCharDiff_def, bivarShellCharPos_def, bivarShellCharNeg_def]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, h5p, h5n, Finset.sum_empty,
      sub_self]
  have h6 : bivarShellCharDiff 7 q₆ 0 =
      -(LaurentPolynomial.monomial ℤ 1 1 + LaurentPolynomial.monomial ℤ (-1) (-1)) := by
    rw [bivarShellCharDiff_def, bivarShellCharPos_def, bivarShellCharNeg_def]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, h6p, Finset.sum_empty, h6n,
      zero_sub]
    rw [Finset.sum_pair (by decide : ((-1 : ℤ), (-1 : ℤ)) ≠ (1, 1)), add_comm]
  have hne : bivarShellCharDiff 7 q₅ 0 ≠ bivarShellCharDiff 7 q₆ 0 := by
    intro heq
    have hc := congrArg (fun f : BivariateLaurent ℤ ↦ (f.coeff 1).coeff 1) heq
    rw [h5, h6] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      LaurentPolynomial.coeff_coeff_monomial] at hc
    norm_num at hc
  refine ⟨hne, ?_⟩
  obtain ⟨u, v, _, _, _, _, ⟨σ₀, hσ₀_gt, hσ₀⟩, hsep⟩ :=
    first_differing_shell_separates_eta 7 7 q₅ q₆ 0 (fun j hj ↦ by omega) hne
  exact ⟨⟨u, v, σ₀, hσ₀_gt, hσ₀⟩, hsep⟩

/-! ### Deck-sum algebraic identity and rational generating function (§5.2) -/

/-- The `j`-th deck root of unity `ζ_j = exp(i (P + 1) π j / P)` for `L(P, q)`. -/
noncomputable def deckZeta (P j : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((P + 1 : ℕ) : ℝ) * Real.pi * j / P)

theorem deckZeta_def (P j : ℕ) :
    deckZeta P j = Complex.exp (Complex.I * ((P + 1 : ℕ) : ℝ) * Real.pi * j / P) := (rfl)

/-- The `j`-th deck-sum coefficient sequence `c_{P,q,δ,j}(k)` at level `k`. -/
noncomputable def deckCoeff (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j k : ℕ) : ℂ :=
  -(1 / (P : ℂ)) *
    ∑ r ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - r) *
      ∑ m₁ ∈ Finset.range (r + 1),
        let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
        let w₂ : ℂ := deckZeta P j ^ q.val.val
        (w₁ ^ (2 * m₁ + 1) - w₁⁻¹ ^ (2 * m₁ + 1)) *
          (w₂ ^ (2 * (r - m₁) + 1) - w₂⁻¹ ^ (2 * (r - m₁) + 1))

theorem deckCoeff_def (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j k : ℕ) :
    deckCoeff P q δ j k =
      -(1 / (P : ℂ)) *
        ∑ r ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - r) *
          ∑ m₁ ∈ Finset.range (r + 1),
            let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
            let w₂ : ℂ := deckZeta P j ^ q.val.val
            (w₁ ^ (2 * m₁ + 1) - w₁⁻¹ ^ (2 * m₁ + 1)) *
              (w₂ ^ (2 * (r - m₁) + 1) - w₂⁻¹ ^ (2 * (r - m₁) + 1)) := (rfl)

private theorem deckZeta_zero (P : ℕ) : deckZeta P 0 = 1 := by
  simp [deckZeta_def]

private theorem deckZeta_eq_pow (P j : ℕ) : deckZeta P j = deckZeta P 1 ^ j := by
  rw [deckZeta_def, deckZeta_def, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem norm_deckZeta (P j : ℕ) : ‖deckZeta P j‖ = 1 := by
  rw [deckZeta_def]
  have hrew : Complex.I * ((P + 1 : ℕ) : ℝ) * Real.pi * j / P =
      (((((P + 1 : ℕ) : ℝ) * Real.pi * j / P : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private theorem deckZeta_one_pow_P {P : ℕ} (hP : Odd P) : deckZeta P 1 ^ P = 1 := by
  obtain ⟨m, rfl⟩ := hP
  have hP0 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
  rw [deckZeta_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨m + 1, ?_⟩
  push_cast
  field_simp
  ring

private theorem sum_deckZeta_zpow {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P) (n : ℤ) :
    ∑ j ∈ Finset.range P, deckZeta P j ^ n = if (P : ℤ) ∣ n then (P : ℂ) else 0 := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpowP := deckZeta_one_pow_P hP
  have hterm : ∀ j ∈ Finset.range P, deckZeta P j ^ n = (deckZeta P 1 ^ n) ^ j := fun j _ ↦ by
    rw [deckZeta_eq_pow P j, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    simp [zpow_mul, zpow_natCast, hpowP]
  · have hne1 : deckZeta P 1 ^ n ≠ 1 := by
      intro h1
      rw [deckZeta_def, ← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hdiv : (n : ℂ) * (((P + 1 : ℕ) : ℝ) * Real.pi * (1 : ℕ) / P) =
          (k : ℂ) * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc (n : ℂ) * (((P + 1 : ℕ) : ℝ) * Real.pi * (1 : ℕ) / P) * Complex.I
            = (n : ℂ) * (Complex.I * ((P + 1 : ℕ) : ℝ) * Real.pi * (1 : ℕ) / P) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (k : ℂ) * (2 * Real.pi) * Complex.I := by ring
      have hc : (n : ℂ) * ((P + 1 : ℕ) : ℂ) = (k : ℂ) * 2 * (P : ℂ) := by
        apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        have h1' := congrArg (· * (P : ℂ)) hdiv
        have h2' : (n : ℂ) * (((P + 1 : ℕ) : ℝ) * Real.pi * (1 : ℕ) / P) * (P : ℂ) =
            (n : ℂ) * ((P + 1 : ℕ) : ℂ) * (Real.pi : ℂ) := by
          field_simp; push_cast; ring
        rw [h2'] at h1'
        calc (n : ℂ) * ((P + 1 : ℕ) : ℂ) * (Real.pi : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ)) * (P : ℂ) := h1'
          _ = (k : ℂ) * 2 * (P : ℂ) * (Real.pi : ℂ) := by ring
      have hint : n * ((P + 1 : ℕ) : ℤ) = k * 2 * (P : ℤ) := by exact_mod_cast hc
      obtain ⟨m, rfl⟩ := hP
      have hcop : IsCoprime ((2 * m + 1 : ℕ) : ℤ) ((2 * m + 1 + 1 : ℕ) : ℤ) :=
        ⟨-1, 1, by push_cast; ring⟩
      exact hdvd (hcop.dvd_of_dvd_mul_right ⟨k * 2, by linarith⟩)
    rw [geom_sum_eq hne1 P, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hpowP, one_zpow, sub_self, zero_div]

private theorem deckCoeff_zero_eq_zero (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (k : ℕ) :
    deckCoeff P q δ 0 k = 0 := by
  rw [deckCoeff_def]
  have hw2 : deckZeta P 0 ^ q.val.val = 1 := by rw [deckZeta_zero, one_pow]
  have hsum : (∑ r ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - r) *
      ∑ m₁ ∈ Finset.range (r + 1),
        let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P 0
        let w₂ : ℂ := deckZeta P 0 ^ q.val.val
        (w₁ ^ (2 * m₁ + 1) - w₁⁻¹ ^ (2 * m₁ + 1)) *
          (w₂ ^ (2 * (r - m₁) + 1) - w₂⁻¹ ^ (2 * (r - m₁) + 1))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [Finset.sum_eq_zero fun m₁ _ ↦ by dsimp only; rw [hw2, inv_one, one_pow, sub_self,
        mul_zero], mul_zero]
  rw [hsum, mul_zero]

private def oddCoord (m : ℕ) (b : Bool) : ℤ :=
  if b then 2 * (m : ℤ) + 1 else -(2 * (m : ℤ) + 1)

private def oddSgn (b : Bool) : ℤ :=
  if b then 1 else -1

private theorem odd_oddCoord (m : ℕ) (b : Bool) : Odd (oddCoord m b) := by
  cases b <;> simp only [oddCoord, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨-(m : ℤ) - 1, by omega⟩
  · exact ⟨(m : ℤ), by omega⟩

private theorem natAbs_oddCoord (m : ℕ) (b : Bool) : (oddCoord m b).natAbs = 2 * m + 1 := by
  cases b <;> simp only [oddCoord, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem oddCoord_lt_zero_iff (m : ℕ) (b : Bool) : oddCoord m b < 0 ↔ b = false := by
  cases b <;> simp only [oddCoord, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, iff_false,
    iff_true, not_lt]
  · linarith [Nat.cast_nonneg (α := ℤ) m]
  · linarith [Nat.cast_nonneg (α := ℤ) m]

private theorem pow_sub_inv_pow_eq_sum_bool (w : ℂ) (m : ℕ) :
    w ^ (2 * m + 1) - w⁻¹ ^ (2 * m + 1) =
      ∑ b : Bool, (oddSgn b : ℂ) * w ^ oddCoord m b := by
  rw [Fintype.sum_bool]
  simp only [oddSgn, oddCoord, ↓reduceIte, Bool.false_eq_true, Int.cast_one, one_mul,
    Int.cast_neg, neg_one_mul, sub_eq_add_neg]
  have hexp : 2 * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hexp, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]

private theorem odd_int_ne_zero {z : ℤ} (hz : Odd z) : z ≠ 0 := by
  obtain ⟨t, rfl⟩ := hz; omega

private theorem one_le_natAbs_of_odd {z : ℤ} (hz : Odd z) : 1 ≤ z.natAbs :=
  Int.natAbs_pos.mpr (odd_int_ne_zero hz)

private theorem oddCoord_recover {z : ℤ} (hz : Odd z) :
    oddCoord ((z.natAbs - 1) / 2) (decide (0 < z)) = z := by
  have hz1 : 1 ≤ z.natAbs := one_le_natAbs_of_odd hz
  have hmod : z % 2 = 1 := by obtain ⟨t, rfl⟩ := hz; omega
  by_cases hpos : 0 < z
  · simp only [oddCoord, decide_eq_true hpos, ↓reduceIte]; omega
  · have hneg : z < 0 := by omega
    simp only [oddCoord, decide_eq_false (not_lt.mpr hneg.le), Bool.false_eq_true, ↓reduceIte]
    omega

private theorem decide_pos_oddCoord (m : ℕ) (b : Bool) :
    decide (0 < oddCoord m b) = b := by
  cases b <;> simp only [oddCoord, ↓reduceIte, Bool.false_eq_true, decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt]
  · linarith [Nat.cast_nonneg (α := ℤ) m]
  · linarith [Nat.cast_nonneg (α := ℤ) m]

private theorem pow_neg_one_mul_oddSgn_eq_signParity (k r m₁ m₂ : ℕ) (b₁ b₂ : Bool) :
    -((-1 : ℂ) ^ (k - r) * ((oddSgn b₁ : ℂ) * (oddSgn b₂ : ℂ))) =
      (-1 : ℂ) ^ ((k - r) + 1 + signParity (oddCoord m₁ b₁, oddCoord m₂ b₂)) := by
  have hpar : signParity (oddCoord m₁ b₁, oddCoord m₂ b₂) =
      (if b₁ then 0 else 1) + (if b₂ then 0 else 1) := by
    rw [signParity_def]
    congr 1
    · cases b₁ <;> simp [oddCoord_lt_zero_iff]
    · cases b₂ <;> simp [oddCoord_lt_zero_iff]
  rw [hpar]
  cases b₁ <;> cases b₂ <;>
    simp only [oddSgn, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg,
      add_zero, zero_add] <;>
    rw [pow_add] <;> norm_num <;> ring

/-- **Algebraic deck-sum identity (`§5.2`).**
Summing `deckCoeff P q δ j k` over nontrivial deck elements `1 ≤ j ≤ P - 1` reproduces the
level-`k` spin-Fourier congruence residue `Δ_k(P, q; e^{iδ})`. -/
theorem sum_deckCoeff_eq_shellCharDiff {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) (δ : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 P, deckCoeff P q δ j k =
      spinCharEval (Circle.exp δ) (shellCharDiff P q k) := by
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIco : ∑ j ∈ Finset.Ico 1 P, deckCoeff P q δ j k =
      ∑ j ∈ Finset.range P, deckCoeff P q δ j k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < P),
      deckCoeff_zero_eq_zero, zero_add]
  rw [hIco]
  let u : ℂ := Complex.exp ((δ : ℂ) * Complex.I)
  have hu_circ : ((Circle.exp δ : Circle) : ℂ) = u := Circle.coe_exp δ
  have hterm_j : ∀ j ∈ Finset.range P,
      deckCoeff P q δ j k =
        ∑ r ∈ Finset.range (k + 1),
          ∑ m₁ ∈ Finset.range (r + 1),
            ∑ b : Bool × Bool,
              (-(1 / (P : ℂ)) * (-1 : ℂ) ^ (k - r) *
                  ((oddSgn b.1 : ℂ) * (oddSgn b.2 : ℂ)) * u ^ oddCoord m₁ b.1) *
                deckZeta P j ^ (oddCoord m₁ b.1 + (q.val.val : ℤ) * oddCoord (r - m₁) b.2) := by
    intro j _
    rw [deckCoeff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    dsimp only
    rw [pow_sub_inv_pow_eq_sum_bool, pow_sub_inv_pow_eq_sum_bool,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hz_ne : deckZeta P j ≠ 0 := by rw [deckZeta_def]; exact Complex.exp_ne_zero _
    rw [mul_zpow u (deckZeta P j) (oddCoord m₁ b₁), ← zpow_natCast (deckZeta P j),
      ← zpow_mul, zpow_add₀ hz_ne]
    ring
  rw [Finset.sum_congr rfl hterm_j, Finset.sum_comm]
  have hswap1 :
      (∑ r ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range P,
            ∑ m₁ ∈ Finset.range (r + 1),
              ∑ b : Bool × Bool,
                (-(1 / (P : ℂ)) * (-1 : ℂ) ^ (k - r) *
                    ((oddSgn b.1 : ℂ) * (oddSgn b.2 : ℂ)) * u ^ oddCoord m₁ b.1) *
                  deckZeta P j ^ (oddCoord m₁ b.1 + (q.val.val : ℤ) * oddCoord (r - m₁) b.2)) =
        ∑ r ∈ Finset.range (k + 1),
          ∑ m₁ ∈ Finset.range (r + 1),
            ∑ b : Bool × Bool,
              if (P : ℤ) ∣ (oddCoord m₁ b.1 + (q.val.val : ℤ) * oddCoord (r - m₁) b.2) then
                (-(-1 : ℂ) ^ (k - r) * ((oddSgn b.1 : ℂ) * (oddSgn b.2 : ℂ))) *
                  u ^ oddCoord m₁ b.1
              else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, sum_deckZeta_zpow hP hP3]
    split_ifs with hdvd
    · field_simp
    · rw [mul_zero]
  rw [hswap1]
  have hNeP : NeZero P := ⟨by omega⟩
  have hq_cast : ((q.val.val : ℕ) : ZMod P) = (q : ZMod P) := ZMod.natCast_zmod_val q.val
  have hcong_iff : ∀ a : ℤ × ℤ,
      ((P : ℤ) ∣ (a.1 + (q.val.val : ℤ) * a.2)) ↔
        (a.1 : ZMod P) + (q : ZMod P) * (a.2 : ZMod P) = 0 := fun a ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      hq_cast]
  have hr_shell : ∀ r ∈ Finset.range (k + 1),
      (∑ m₁ ∈ Finset.range (r + 1),
          ∑ b : Bool × Bool,
            if (P : ℤ) ∣ (oddCoord m₁ b.1 + (q.val.val : ℤ) * oddCoord (r - m₁) b.2) then
              (-(-1 : ℂ) ^ (k - r) * ((oddSgn b.1 : ℂ) * (oddSgn b.2 : ℂ))) *
                u ^ oddCoord m₁ b.1
            else 0) =
        ∑ a ∈ affineShell P q k (k - r),
          (-1 : ℂ) ^ ((k - r) + 1 + signParity a) * u ^ a.1 := by
    intro r hr
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun x : ℕ × (Bool × Bool) ↦ (oddCoord x.1 x.2.1, oddCoord (r - x.1) x.2.2))
      (fun a : ℤ × ℤ ↦ ((a.1.natAbs - 1) / 2, (decide (0 < a.1), decide (0 < a.2))))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      rw [mem_affineShell]
      refine ⟨odd_oddCoord _ _, odd_oddCoord _ _, (hcong_iff _).mp hx.2, ?_⟩
      rw [spinOneNorm_def, natAbs_oddCoord, natAbs_oddCoord]
      omega
    · intro a ha
      rw [mem_affineShell] at ha
      obtain ⟨h1, h2, hcong, hnorm⟩ := ha
      have ha1_abs := one_le_natAbs_of_odd h1
      have ha2_abs := one_le_natAbs_of_odd h2
      have ha1_mod : a.1.natAbs % 2 = 1 := by obtain ⟨t, ht⟩ := h1; omega
      have ha2_mod : a.2.natAbs % 2 = 1 := by obtain ⟨t, ht⟩ := h2; omega
      have htwo := two_mul_spinOneNorm h1 h2
      rw [hnorm] at htwo
      have hm1_le : (a.1.natAbs - 1) / 2 ≤ r := by omega
      have hsub : r - (a.1.natAbs - 1) / 2 = (a.2.natAbs - 1) / 2 := by omega
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Nat.lt_succ_of_le hm1_le, Finset.mem_univ _⟩, ?_⟩
      rw [oddCoord_recover h1, hsub, oddCoord_recover h2]
      exact (hcong_iff a).mpr hcong
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have hm1_le : x.1 ≤ r := Nat.lt_succ_iff.mp hx.1.1
      ext
      · dsimp only; rw [natAbs_oddCoord]; omega
      · exact decide_pos_oddCoord x.1 x.2.1
      · exact decide_pos_oddCoord (r - x.1) x.2.2
    · intro a ha
      rw [mem_affineShell] at ha
      obtain ⟨h1, h2, _, hnorm⟩ := ha
      have ha1_abs := one_le_natAbs_of_odd h1
      have ha2_abs := one_le_natAbs_of_odd h2
      have ha1_mod : a.1.natAbs % 2 = 1 := by obtain ⟨t, ht⟩ := h1; omega
      have ha2_mod : a.2.natAbs % 2 = 1 := by obtain ⟨t, ht⟩ := h2; omega
      have htwo := two_mul_spinOneNorm h1 h2
      rw [hnorm] at htwo
      have hsub : r - (a.1.natAbs - 1) / 2 = (a.2.natAbs - 1) / 2 := by omega
      ext
      · exact oddCoord_recover h1
      · dsimp only; rw [hsub]; exact oddCoord_recover h2
    · intro x _
      dsimp only
      rw [neg_mul, pow_neg_one_mul_oddSgn_eq_signParity k r x.1 (r - x.1) x.2.1 x.2.2]
  rw [Finset.sum_congr rfl hr_shell]
  have hsplit : ∀ r' : ℕ,
      (∑ a ∈ affineShell P q k r', (-1 : ℂ) ^ (r' + 1 + signParity a) * u ^ a.1) =
        (∑ a ∈ posParityShell P q k r', u ^ a.1) -
          (∑ a ∈ negParityShell P q k r', u ^ a.1) := fun r' ↦ by
    have hunion : affineShell P q k r' =
        posParityShell P q k r' ∪ negParityShell P q k r' := by
      ext a
      simp only [Finset.mem_union, mem_posParityShell, mem_negParityShell, mem_affineShell]
      constructor
      · intro ha
        by_cases hpar : signParity a % 2 = (r' + 1) % 2
        · exact Or.inl ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hpar⟩
        · exact Or.inr ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, by omega⟩
      · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩) <;> exact ⟨h1, h2, h3, h4⟩
    have hdisj : Disjoint (posParityShell P q k r') (negParityShell P q k r') := by
      rw [Finset.disjoint_left]
      intro a hp hn
      rw [mem_posParityShell] at hp; rw [mem_negParityShell] at hn; omega
    rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
      (Finset.sum_congr rfl fun a ha ↦ ?_)
    · rw [mem_posParityShell] at ha
      rw [(Nat.even_iff.mpr (by omega)).neg_one_pow, one_mul]
    · rw [mem_negParityShell] at ha
      rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]; ring
  have hrev :
      (∑ r ∈ Finset.range (k + 1),
          ∑ a ∈ affineShell P q k (k - r), (-1 : ℂ) ^ ((k - r) + 1 + signParity a) * u ^ a.1) =
        ∑ r' ∈ Finset.range (k + 1),
          ∑ a ∈ affineShell P q k r', (-1 : ℂ) ^ (r' + 1 + signParity a) * u ^ a.1 :=
    Finset.sum_bij (fun r _ ↦ k - r)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂; omega)
      (fun r' hr' ↦ ⟨k - r', Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hr'; omega),
        by have := Finset.mem_range.mp hr'; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrev]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, shellCharDiff_def, map_sub, shellCharPos_def, shellCharNeg_def,
    map_sum, map_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [spinCharEval_T, hu_circ]
  · rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [spinCharEval_T, hu_circ]

private theorem hasSum_oddGeom {w t : ℂ} (hw : ‖w‖ = 1) (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ ↦ (w ^ (2 * m + 1) - w⁻¹ ^ (2 * m + 1)) * t ^ m)
      ((w - w⁻¹) * (1 + t) / ((1 - w ^ 2 * t) * (1 - w⁻¹ ^ 2 * t))) := by
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  have hwinv_norm : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hs1 : HasSum (fun m : ℕ ↦ w * (w ^ 2 * t) ^ m) (w * (1 - w ^ 2 * t)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one
      (by rw [norm_mul, norm_pow, hw, one_pow, one_mul]; exact ht)).mul_left w
  have hs2 : HasSum (fun m : ℕ ↦ w⁻¹ * (w⁻¹ ^ 2 * t) ^ m) (w⁻¹ * (1 - w⁻¹ ^ 2 * t)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one
      (by rw [norm_mul, norm_pow, hwinv_norm, one_pow, one_mul]; exact ht)).mul_left w⁻¹
  have h1_ne : 1 - w ^ 2 * t ≠ 0 := fun h0 ↦ by
    have : ‖w ^ 2 * t‖ = 1 := by rw [show w ^ 2 * t = 1 by linear_combination -h0, norm_one]
    rw [norm_mul, norm_pow, hw, one_pow, one_mul] at this; linarith
  have h2_ne : 1 - w⁻¹ ^ 2 * t ≠ 0 := fun h0 ↦ by
    have : ‖w⁻¹ ^ 2 * t‖ = 1 := by rw [show w⁻¹ ^ 2 * t = 1 by linear_combination -h0, norm_one]
    rw [norm_mul, norm_pow, hwinv_norm, one_pow, one_mul] at this; linarith
  have hval : w * (1 - w ^ 2 * t)⁻¹ - w⁻¹ * (1 - w⁻¹ ^ 2 * t)⁻¹ =
      (w - w⁻¹) * (1 + t) / ((1 - w ^ 2 * t) * (1 - w⁻¹ ^ 2 * t)) := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_sub_div w w⁻¹ h1_ne h2_ne]
    congr 1
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
    calc w * (1 - w⁻¹ ^ 2 * t) - (1 - w ^ 2 * t) * w⁻¹
        = w - w⁻¹ + t * (w * (w * w⁻¹) - w⁻¹ * (w * w⁻¹)) := by ring
      _ = (w - w⁻¹) * (1 + t) := by rw [hww]; ring
  rw [← hval]
  refine (hs1.sub hs2).congr_fun fun m ↦ ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ']
  ring

private theorem summable_norm_oddGeom {w t : ℂ} (hw : ‖w‖ = 1) (ht : ‖t‖ < 1) :
    Summable fun m : ℕ ↦ ‖(w ^ (2 * m + 1) - w⁻¹ ^ (2 * m + 1)) * t ^ m‖ := by
  have hwinv_norm : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  refine Summable.of_nonneg_of_le (f := fun m : ℕ ↦ 2 * ‖t‖ ^ m) (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left 2)
  rw [norm_mul, norm_pow]
  have hsub : ‖w ^ (2 * m + 1) - w⁻¹ ^ (2 * m + 1)‖ ≤ 2 := by
    calc ‖w ^ (2 * m + 1) - w⁻¹ ^ (2 * m + 1)‖
        ≤ ‖w ^ (2 * m + 1)‖ + ‖w⁻¹ ^ (2 * m + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_pow, hw, hwinv_norm]; norm_num
  exact mul_le_mul_of_nonneg_right hsub (pow_nonneg (norm_nonneg t) m)

/-- Denominator root list `L_j` of length `4` for the `j`-th deck generating function. -/
@[expose] noncomputable def deckList (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ) : List ℂ :=
  let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
  let w₂ : ℂ := deckZeta P j ^ q.val.val
  [w₁ ^ 2, w₁⁻¹ ^ 2, w₂ ^ 2, w₂⁻¹ ^ 2]

/-- Numerator polynomial `A_j(X)` for the `j`-th deck generating function. -/
noncomputable def deckPoly (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ) : Polynomial ℂ :=
  let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
  let w₂ : ℂ := deckZeta P j ^ q.val.val
  Polynomial.C (-((w₁ - w₁⁻¹) * (w₂ - w₂⁻¹) / (P : ℂ))) * (1 + Polynomial.X)

@[simp]
theorem deckList_length (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ) :
    (deckList P q δ j).length = 4 := rfl

/-- Pole-avoidance condition `sin(π j / P + δ) ≠ 0` on `|δ| < π / P` for `1 ≤ j < P`. -/
theorem sin_shift_ne_zero_of_abs_lt_deck {P j : ℕ} (hj1 : 1 ≤ j) (hjP : j < P)
    {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 0 < Real.pi * (j : ℝ) / (P : ℝ) + δ := by
    have hdiv_ge : Real.pi / (P : ℝ) ≤ Real.pi * (j : ℝ) / (P : ℝ) :=
      div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos, (Nat.one_le_cast.mpr hj1 : (1 : ℝ) ≤ j)]) hP_pos.le
    linarith [(abs_lt.mp hδ).1]
  have hhi : Real.pi * (j : ℝ) / (P : ℝ) + δ < Real.pi := by
    have hj_le : (j : ℝ) ≤ (P : ℝ) - 1 := by exact_mod_cast (by omega : (j : ℤ) ≤ (P : ℤ) - 1)
    have hdiv_le : Real.pi * (j : ℝ) / (P : ℝ) ≤ Real.pi - Real.pi / (P : ℝ) := by
      rw [div_le_iff₀ hP_pos,
        show (Real.pi - Real.pi / (P : ℝ)) * (P : ℝ) = Real.pi * ((P : ℝ) - 1) by
          field_simp [hP_pos.ne']]
      exact mul_le_mul_of_nonneg_left hj_le Real.pi_pos.le
    linarith [(abs_lt.mp hδ).2]
  exact (Real.sin_pos_of_pos_of_lt_pi hlo hhi).ne'

/-- Whenever `1 ≤ j < P` and `sin(π j / P + δ) ≠ 0`, every denominator root `w ∈ deckList P q δ j`
lies on the unit circle (`‖w‖ ≤ 1`) and avoids `1` (`w ≠ 1`). -/
theorem deckList_mem_props {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hjP : j < P)
    (hsin : Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    ∀ w ∈ deckList P q δ j, ‖w‖ ≤ 1 ∧ w ≠ 1 := by
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ₁ : ℝ := ((P + 1 : ℕ) : ℝ) * Real.pi * j / P + δ
  let θ₂ : ℝ := ((P + 1 : ℕ) : ℝ) * Real.pi * j * (q.val.val : ℝ) / P
  let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
  let w₂ : ℂ := deckZeta P j ^ q.val.val
  have hw1_eq : w₁ = Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    dsimp only [w₁, θ₁]; rw [deckZeta_def, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw2_eq : w₂ = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    dsimp only [w₂, θ₂]; rw [deckZeta_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw1_norm : ‖w₁‖ = 1 := by rw [hw1_eq, Complex.norm_exp_ofReal_mul_I]
  have hw2_norm : ‖w₂‖ = 1 := by rw [hw2_eq, Complex.norm_exp_ofReal_mul_I]
  have hθ1_ne : ∀ n : ℤ, θ₁ ≠ n * Real.pi := by
    intro n heq
    have hmod : θ₁ = (j : ℝ) * Real.pi + (Real.pi * (j : ℝ) / (P : ℝ) + δ) := by
      dsimp only [θ₁]; push_cast; field_simp; ring
    have hrem : Real.pi * (j : ℝ) / (P : ℝ) + δ = ((n - (j : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    apply hsin
    rw [hrem, Real.sin_int_mul_pi]
  have hθ2_ne : ∀ n : ℤ, θ₂ ≠ n * Real.pi := by
    intro n heq
    have hc : (((P + 1 : ℕ) : ℝ) * (j : ℝ) * (q.val.val : ℝ)) = (n : ℝ) * (P : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      have h1 := congrArg (· * (P : ℝ)) heq
      have h2 : θ₂ * P = (((P + 1 : ℕ) : ℝ) * (j : ℝ) * (q.val.val : ℝ)) * Real.pi := by
        dsimp only [θ₂]; field_simp
      rw [h2] at h1; linarith
    have hint : ((P + 1 : ℕ) : ℤ) * (j : ℤ) * (q.val.val : ℤ) = n * (P : ℤ) := by
      exact_mod_cast hc
    have hcop_q : Nat.Coprime P q.val.val := by
      have hNeP : NeZero P := ⟨by omega⟩
      have hu : IsUnit ((q.val.val : ℕ) : ZMod P) := by rw [ZMod.natCast_zmod_val]; exact q.isUnit
      exact ((ZMod.isUnit_iff_coprime q.val.val P).mp hu).symm
    have hcop_qZ : IsCoprime (P : ℤ) (q.val.val : ℤ) :=
      ⟨Nat.gcdA P q.val.val, Nat.gcdB P q.val.val, by
        have hg := Nat.gcd_eq_gcd_ab P q.val.val
        rw [hcop_q.gcd_eq_one, Nat.cast_one] at hg; linarith⟩
    have hdvd1 : (P : ℤ) ∣ ((P + 1 : ℕ) : ℤ) * (j : ℤ) :=
      hcop_qZ.dvd_of_dvd_mul_right ⟨n, by rw [hint, mul_comm]⟩
    obtain ⟨m, rfl⟩ := hP
    have hcop_P1 : IsCoprime ((2 * m + 1 : ℕ) : ℤ) ((2 * m + 1 + 1 : ℕ) : ℤ) :=
      ⟨-1, 1, by push_cast; ring⟩
    have hle : 2 * m + 1 ≤ j :=
      Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp (hcop_P1.dvd_of_dvd_mul_left hdvd1))
    omega
  have hexp_sq_ne : ∀ (θ : ℝ), (∀ n : ℤ, θ ≠ n * Real.pi) →
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ≠ 1 := fun θ hθ h1 ↦ by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hdiv : (θ : ℂ) = (n : ℂ) * (Real.pi : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      calc (θ : ℂ) * Complex.I = (2 : ℕ) * ((θ : ℂ) * Complex.I) / 2 := by push_cast; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) / 2 := by rw [hn]
        _ = (n : ℂ) * (Real.pi : ℂ) * Complex.I := by ring
    exact hθ n (by exact_mod_cast hdiv)
  have hw1_sq_ne : w₁ ^ 2 ≠ 1 := by rw [hw1_eq]; exact hexp_sq_ne θ₁ hθ1_ne
  have hw2_sq_ne : w₂ ^ 2 ≠ 1 := by rw [hw2_eq]; exact hexp_sq_ne θ₂ hθ2_ne
  have hinv_sq_ne : ∀ w : ℂ, w ^ 2 ≠ 1 → w⁻¹ ^ 2 ≠ 1 := fun w hw h1 ↦ by
    apply hw; rw [inv_pow] at h1; exact inv_eq_one.mp h1
  intro w hw
  simp only [deckList, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨by rw [norm_pow, hw1_norm, one_pow], hw1_sq_ne⟩
  · exact ⟨by rw [norm_pow, norm_inv, hw1_norm, inv_one, one_pow], hinv_sq_ne w₁ hw1_sq_ne⟩
  · exact ⟨by rw [norm_pow, hw2_norm, one_pow], hw2_sq_ne⟩
  · exact ⟨by rw [norm_pow, norm_inv, hw2_norm, inv_one, one_pow], hinv_sq_ne w₂ hw2_sq_ne⟩

/-- **Exact rational generating function for each deck summand (`1 ≤ j ≤ P - 1`).** -/
theorem hasSum_deckCoeff_rational_gf (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ)
    {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ deckCoeff P q δ j k * t ^ k)
      ((deckPoly P q δ j).eval t / ((deckList P q δ j).map fun w ↦ 1 - w * t).prod) := by
  let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
  let w₂ : ℂ := deckZeta P j ^ q.val.val
  have hw1 : ‖w₁‖ = 1 := by
    dsimp only [w₁]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_deckZeta, mul_one]
  have hw2 : ‖w₂‖ = 1 := by dsimp only [w₂]; rw [norm_pow, norm_deckZeta, one_pow]
  let g₁ : ℕ → ℂ := fun m ↦ (w₁ ^ (2 * m + 1) - w₁⁻¹ ^ (2 * m + 1)) * t ^ m
  let g₂ : ℕ → ℂ := fun m ↦ (w₂ ^ (2 * m + 1) - w₂⁻¹ ^ (2 * m + 1)) * t ^ m
  let g₃ : ℕ → ℂ := fun m ↦ (-t) ^ m
  have hg₁_hs := hasSum_oddGeom hw1 ht
  have hg₂_hs := hasSum_oddGeom hw2 ht
  have hg₁_sn := summable_norm_oddGeom hw1 ht
  have hg₂_sn := summable_norm_oddGeom hw2 ht
  have hnt_norm : ‖-t‖ < 1 := by rw [norm_neg]; exact ht
  have hg₃_hs : HasSum g₃ (1 - (-t))⁻¹ := hasSum_geometric_of_norm_lt_one hnt_norm
  have hg₃_sn : Summable fun m : ℕ ↦ ‖g₃ m‖ := by
    simpa [g₃, norm_pow] using summable_geometric_of_norm_lt_one hnt_norm
  have h12_hs : HasSum (fun r ↦ ∑ m₁ ∈ Finset.range (r + 1), g₁ m₁ * g₂ (r - m₁))
      (((w₁ - w₁⁻¹) * (1 + t) / ((1 - w₁ ^ 2 * t) * (1 - w₁⁻¹ ^ 2 * t))) *
        ((w₂ - w₂⁻¹) * (1 + t) / ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) := by
    rw [← hg₁_hs.tsum_eq, ← hg₂_hs.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm hg₁_sn hg₂_sn
  have h123_hs : HasSum
      (fun k ↦ ∑ r ∈ Finset.range (k + 1),
        (∑ m₁ ∈ Finset.range (r + 1), g₁ m₁ * g₂ (r - m₁)) * g₃ (k - r))
      ((((w₁ - w₁⁻¹) * (1 + t) / ((1 - w₁ ^ 2 * t) * (1 - w₁⁻¹ ^ 2 * t))) *
          ((w₂ - w₂⁻¹) * (1 + t) / ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) *
        (1 - (-t))⁻¹) := by
    rw [← h12_hs.tsum_eq, ← hg₃_hs.tsum_eq]
    exact hasSum_sum_range_mul_of_summable_norm
      (summable_norm_sum_mul_range_of_summable_norm hg₁_sn hg₂_sn) hg₃_sn
  have hconst_hs := h123_hs.mul_left (-(1 / (P : ℂ)))
  have h1t_ne : 1 + t ≠ 0 := fun h0 ↦ by
    have : ‖t‖ = 1 := by rw [show t = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  have hval : -(1 / (P : ℂ)) *
      ((((w₁ - w₁⁻¹) * (1 + t) / ((1 - w₁ ^ 2 * t) * (1 - w₁⁻¹ ^ 2 * t))) *
          ((w₂ - w₂⁻¹) * (1 + t) / ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) *
        (1 - (-t))⁻¹) =
      (deckPoly P q δ j).eval t / ((deckList P q δ j).map fun w ↦ 1 - w * t).prod := by
    rw [show 1 - (-t) = 1 + t by ring]
    dsimp only [deckPoly, deckList]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    calc -(1 / (P : ℂ)) *
          ((((w₁ - w₁⁻¹) * (1 + t) / ((1 - w₁ ^ 2 * t) * (1 - w₁⁻¹ ^ 2 * t))) *
              ((w₂ - w₂⁻¹) * (1 + t) / ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) *
            (1 + t)⁻¹)
        = (-((w₁ - w₁⁻¹) * (w₂ - w₂⁻¹) / (P : ℂ)) * ((1 + t) * (1 + t)⁻¹) * (1 + t)) /
            ((1 - w₁ ^ 2 * t) * ((1 - w₁⁻¹ ^ 2 * t) *
              ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (-((w₁ - w₁⁻¹) * (w₂ - w₂⁻¹) / (P : ℂ)) * (1 + t)) /
            ((1 - w₁ ^ 2 * t) * ((1 - w₁⁻¹ ^ 2 * t) *
              ((1 - w₂ ^ 2 * t) * (1 - w₂⁻¹ ^ 2 * t)))) := by rw [mul_inv_cancel₀ h1t_ne, mul_one]
  rw [← hval]
  refine hconst_hs.congr_fun fun k ↦ ?_
  rw [deckCoeff_def, mul_assoc]; congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have htk : t ^ k = t ^ r * t ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hr_le]
  dsimp only [g₁, g₂, g₃]
  rw [htk, neg_pow t (k - r)]
  have hinner :
      (∑ m₁ ∈ Finset.range (r + 1),
          (w₁ ^ (2 * m₁ + 1) - w₁⁻¹ ^ (2 * m₁ + 1)) * t ^ m₁ *
            ((w₂ ^ (2 * (r - m₁) + 1) - w₂⁻¹ ^ (2 * (r - m₁) + 1)) * t ^ (r - m₁))) =
        (∑ m₁ ∈ Finset.range (r + 1),
          (w₁ ^ (2 * m₁ + 1) - w₁⁻¹ ^ (2 * m₁ + 1)) *
            (w₂ ^ (2 * (r - m₁) + 1) - w₂⁻¹ ^ (2 * (r - m₁) + 1))) * t ^ r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    have hm1_le : m₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    rw [← show t ^ m₁ * t ^ (r - m₁) = t ^ r by rw [← pow_add, Nat.add_sub_of_le hm1_le]]; ring
  rw [hinner]; ring

/-- Trigonometric form of `(deckPoly P q δ j).eval 1 / ∏_{w ∈ deckList P q δ j} (1 - w)`. -/
theorem deck_zero_term_trig (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) (j : ℕ) :
    (deckPoly P q δ j).eval 1 / ((deckList P q δ j).map fun w ↦ 1 - w).prod =
      (1 / (2 * (P : ℂ))) *
        ((Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) *
          Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P))⁻¹ : ℂ) := by
  let θ₁ : ℝ := ((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ
  let θ₂ : ℝ := ((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P
  let w₁ : ℂ := Complex.exp ((δ : ℂ) * Complex.I) * deckZeta P j
  let w₂ : ℂ := deckZeta P j ^ q.val.val
  have hw1_eq : w₁ = Complex.exp ((θ₁ : ℂ) * Complex.I) := by
    dsimp only [w₁, θ₁]; rw [deckZeta_def, ← Complex.exp_add]; congr 1; push_cast; ring
  have hw2_eq : w₂ = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    dsimp only [w₂, θ₂]; rw [deckZeta_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw1_ne : w₁ ≠ 0 := by rw [hw1_eq]; exact Complex.exp_ne_zero _
  have hw2_ne : w₂ ≠ 0 := by rw [hw2_eq]; exact Complex.exp_ne_zero _
  have hsub_sin : ∀ θ : ℝ,
      Complex.exp ((θ : ℂ) * Complex.I) - (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        2 * Complex.I * (Real.sin θ : ℂ) := fun θ ↦ by
    rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]; ring_nf; rw [Complex.I_sq]; ring
  have hprod_factor : ∀ w : ℂ, w ≠ 0 →
      (1 - w ^ 2) * (1 - w⁻¹ ^ 2) = -(w - w⁻¹) ^ 2 := fun w hw ↦ by
    rw [show (1 - w ^ 2) * (1 - w⁻¹ ^ 2) = -(w - w⁻¹) ^ 2 + (w * w⁻¹ - 1) ^ 2 by ring,
      mul_inv_cancel₀ hw]; ring
  dsimp only [deckPoly, deckList]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have hden : (1 - w₁ ^ 2) * ((1 - w₁⁻¹ ^ 2) * ((1 - w₂ ^ 2) * (1 - w₂⁻¹ ^ 2))) =
      ((w₁ - w₁⁻¹) * (w₂ - w₂⁻¹)) ^ 2 := by
    rw [show (1 - w₁ ^ 2) * ((1 - w₁⁻¹ ^ 2) * ((1 - w₂ ^ 2) * (1 - w₂⁻¹ ^ 2))) =
        ((1 - w₁ ^ 2) * (1 - w₁⁻¹ ^ 2)) * ((1 - w₂ ^ 2) * (1 - w₂⁻¹ ^ 2)) by ring,
      hprod_factor w₁ hw1_ne, hprod_factor w₂ hw2_ne]; ring
  have hmul_sub : (w₁ - w₁⁻¹) * (w₂ - w₂⁻¹) = -4 * ((Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ)) := by
    rw [show w₁ - w₁⁻¹ = 2 * Complex.I * (Real.sin θ₁ : ℂ) by rw [hw1_eq]; exact hsub_sin θ₁,
      show w₂ - w₂⁻¹ = 2 * Complex.I * (Real.sin θ₂ : ℂ) by rw [hw2_eq]; exact hsub_sin θ₂]
    calc (2 * Complex.I * (Real.sin θ₁ : ℂ)) * (2 * Complex.I * (Real.sin θ₂ : ℂ))
        = 4 * Complex.I ^ 2 * ((Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ)) := by ring
      _ = -4 * ((Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hden, hmul_sub]
  dsimp only [θ₁, θ₂]
  by_cases hP0 : (P : ℂ) = 0
  · simp [hP0]
  · by_cases hsin : (Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) : ℂ) *
        (Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P) : ℂ) = 0
    · rcases mul_eq_zero.mp hsin with h1 | h2
      · simp only [h1, zero_mul, mul_zero, zero_div, div_zero, neg_zero, sq, inv_zero]
      · simp only [h2, zero_mul, mul_zero, zero_div, div_zero, neg_zero, sq, inv_zero]
    · have h4 : (-4 * ((Real.sin (((P + 1 : ℕ) : ℝ) * j * Real.pi / P + δ) : ℂ) *
          (Real.sin (((P + 1 : ℕ) : ℝ) * (q.val.val : ℝ) * j * Real.pi / P) : ℂ))) ≠ 0 :=
        mul_ne_zero (by norm_num) hsin
      field_simp; ring

end Papers.arxiv_2606_06403
