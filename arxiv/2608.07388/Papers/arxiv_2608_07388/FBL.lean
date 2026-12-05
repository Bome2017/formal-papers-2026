module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_07388.FBLNorm
public import Papers.arxiv_2608_07388.LLexpr

import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.PartitionOfUnity
import Papers.arxiv_2608_07388.KakutaniAM
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Universal Property of the Free Banach Lattice $\mathrm{FBL}[E]$ (`arxiv-2608.07388`)

Formalization of the universal lifting property of $\mathrm{FBL}[E]$ from Section 2.1
(`\label{sec:fbl}`, lines 301–310) of David Muñoz-Lahoz, *The Banach lattice Lean library*
(`arXiv:2608.07388`, `2026-08-20`), constructing the canonical lattice-homomorphism lift
$\hat{T} : \mathrm{FBL}[E] \to X$ for any bounded linear operator $T : E \to X$ into a Banach
lattice $X$ and establishing uniqueness and norm equality $\|\hat{T}\| = \|T\|$.

## Main declarations

- **Universal property**: `BanachLattice.FBL.lift`, `BanachLattice.FBL.lift_of`,
  `BanachLattice.FBL.lift_map_sup`, `BanachLattice.FBL.lift_map_inf`,
  `BanachLattice.FBL.norm_lift`, `BanachLattice.FBL.exists_unique_lift`,
  `BanachLattice.FBL.exists_unique_linear_lift`.
- **Concrete non-vacuity benchmarks**: `BanachLattice.witness_fbl_real`,
  `BanachLattice.witness_fbl_fin_two`.

## Source correspondence

- Section 2.1 (`\label{sec:fbl}`, `main.tex` lines 301–310):
  - `exists_unique_lift` (Theorem, L304–310): `BanachLattice.FBL.exists_unique_lift`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_07388

namespace BanachLattice

/-! ### 5. Universal Property of $\mathrm{FBL}[E]$ -/

section UniversalProperty

section LLexprHelpers

private lemma llexpr_eval_const_zero {n : ℕ} (Φ : VectorLattice.LLexpr n)
    {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X] : Φ.eval (fun _ ↦ (0 : X)) = 0 := by
  induction Φ <;> simp_all

private lemma llexpr_eval_hom_eq {n : ℕ} (Φ : VectorLattice.LLexpr n)
    {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y]
    (F : X →ₗ[ℝ] Y) (hsup : ∀ u v : X, F (u ⊔ v) = F u ⊔ F v)
    (hinf : ∀ u v : X, F (u ⊓ v) = F u ⊓ F v) (x : Fin n → X) :
    F (Φ.eval x) = Φ.eval (F ∘ x) := by
  induction Φ with
  | zero => simp | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul _ _ ih => simp [ih] | sup _ _ ih₁ ih₂ => simp [hsup, ih₁, ih₂]
  | inf _ _ ih₁ ih₂ => simp [hinf, ih₁, ih₂]

private lemma llexpr_eval_smul_nonneg_real {n : ℕ} (Φ : VectorLattice.LLexpr n)
    {c : ℝ} (hc : 0 ≤ c) (a : Fin n → ℝ) : Φ.eval (fun k ↦ c * a k) = c * Φ.eval a := by
  induction Φ with
  | zero => simp | var _ => rfl | add _ _ ih₁ ih₂ => simp [ih₁, ih₂, mul_add]
  | smul _ _ ih => simp [ih, smul_eq_mul]; ring
  | sup _ _ ih₁ ih₂ => simp [ih₁, ih₂, mul_max_of_nonneg _ _ hc]
  | inf _ _ ih₁ ih₂ => simp [ih₁, ih₂, mul_min_of_nonneg _ _ hc]

private def llexprLipBound {n : ℕ} : VectorLattice.LLexpr n → ℝ
  | .zero => 0 | .var _ => 1 | .add Φ₁ Φ₂ => llexprLipBound Φ₁ + llexprLipBound Φ₂
  | .smul c Φ => |c| * llexprLipBound Φ
  | .sup Φ₁ Φ₂ => max (llexprLipBound Φ₁) (llexprLipBound Φ₂)
  | .inf Φ₁ Φ₂ => max (llexprLipBound Φ₁) (llexprLipBound Φ₂)

private lemma llexprLipBound_nonneg {n : ℕ} (Φ : VectorLattice.LLexpr n) :
    0 ≤ llexprLipBound Φ := by
  induction Φ with
  | zero => exact le_rfl | var _ => exact zero_le_one | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | smul c _ h => exact mul_nonneg (abs_nonneg c) h | sup _ _ h _ => exact le_max_of_le_left h
  | inf _ _ h _ => exact le_max_of_le_left h

private lemma abs_max_sub_max_le (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ a₂ - max b₁ b₂| ≤ max |a₁ - b₁| |a₂ - b₂| := by
  let d := max |a₁ - b₁| |a₂ - b₂|
  have h1 := abs_le.mp (le_max_left |a₁ - b₁| |a₂ - b₂|)
  have h2 := abs_le.mp (le_max_right |a₁ - b₁| |a₂ - b₂|)
  have hm1 : max a₁ a₂ ≤ max b₁ b₂ + d :=
    (max_le_max (by linarith [h1.2]) (by linarith [h2.2])).trans_eq (max_add_add_right b₁ b₂ d)
  have hm2 : max b₁ b₂ ≤ max a₁ a₂ + d :=
    (max_le_max (by linarith [h1.1]) (by linarith [h2.1])).trans_eq (max_add_add_right a₁ a₂ d)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_min_sub_min_le (a₁ a₂ b₁ b₂ : ℝ) :
    |min a₁ a₂ - min b₁ b₂| ≤ max |a₁ - b₁| |a₂ - b₂| := by
  let d := max |a₁ - b₁| |a₂ - b₂|
  have h1 := abs_le.mp (le_max_left |a₁ - b₁| |a₂ - b₂|)
  have h2 := abs_le.mp (le_max_right |a₁ - b₁| |a₂ - b₂|)
  have hm1 : min a₁ a₂ ≤ min b₁ b₂ + d :=
    (min_le_min (by linarith [h1.2]) (by linarith [h2.2])).trans_eq (min_add_add_right b₁ b₂ d)
  have hm2 : min b₁ b₂ ≤ min a₁ a₂ + d :=
    (min_le_min (by linarith [h1.1]) (by linarith [h2.1])).trans_eq (min_add_add_right a₁ a₂ d)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma llexpr_abs_eval_sub_eval_le {n : ℕ} (Φ : VectorLattice.LLexpr n)
    {a b : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, |a k - b k| ≤ δ) :
    |Φ.eval a - Φ.eval b| ≤ llexprLipBound Φ * δ := by
  induction Φ with
  | zero => simp [llexprLipBound] | var k => simpa [llexprLipBound] using h k
  | add Φ₁ Φ₂ ih₁ ih₂ =>
      simp only [VectorLattice.LLexpr.eval_add, llexprLipBound, add_mul]
      rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add ih₁ ih₂)
  | smul c Φ₁ ih =>
      simp only [VectorLattice.LLexpr.eval_smul, smul_eq_mul, llexprLipBound, mul_assoc, ← mul_sub,
        abs_mul]
      exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)
  | sup Φ₁ Φ₂ ih₁ ih₂ =>
      simp only [VectorLattice.LLexpr.eval_sup, llexprLipBound]
      exact (abs_max_sub_max_le _ _ _ _).trans <| by
        rw [max_mul_of_nonneg _ _ hδ]; exact max_le_max ih₁ ih₂
  | inf Φ₁ Φ₂ ih₁ ih₂ =>
      simp only [VectorLattice.LLexpr.eval_inf, llexprLipBound]
      exact (abs_min_sub_min_le _ _ _ _).trans <| by
        rw [max_mul_of_nonneg _ _ hδ]; exact max_le_max ih₁ ih₂

private lemma map_inf_of_map_sup {X Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    (F : X →ₗ[ℝ] Y) (hsup : ∀ u v : X, F (u ⊔ v) = F u ⊔ F v) (u v : X) :
    F (u ⊓ v) = F u ⊓ F v := by
  rw [show u ⊓ v = -((-u) ⊔ (-v)) by rw [neg_sup, neg_neg, neg_neg],
    map_neg, hsup, map_neg, map_neg, neg_sup, neg_neg, neg_neg]

end LLexprHelpers

section DualAndPrincipalIdealExtension

private lemma monotone_of_map_nonneg {A : Type*}
    [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [Module ℝ A]
    {f : A →ₗ[ℝ] ℝ} (hf : ∀ z : A, 0 ≤ z → 0 ≤ f z) : Monotone f := fun z₁ z₂ h ↦ by
  have := hf (z₂ - z₁) (sub_nonneg.mpr h); rw [map_sub] at this; linarith

private lemma apply_le_orderedDual_abs_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [HasSolidNorm X] (φ : StrongDual ℝ X) (z : X) :
    φ z ≤ OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual φ| |z| := by
  let ψ : OrderedDual X := OrderedDual.toOrderedDual φ
  have h1 := le_abs_self ψ z⁺ (posPart_nonneg z)
  have h2 : -(OrderedDual.ofOrderedDual ψ z⁻) ≤ OrderedDual.ofOrderedDual |ψ| z⁻ := by
    simpa using neg_le_abs ψ z⁻ (negPart_nonneg z)
  have h3 : φ z = OrderedDual.ofOrderedDual ψ z⁺ - OrderedDual.ofOrderedDual ψ z⁻ := by
    rw [← map_sub, posPart_sub_negPart]; rfl
  have h4 : OrderedDual.ofOrderedDual |ψ| |z| =
      OrderedDual.ofOrderedDual |ψ| z⁺ + OrderedDual.ofOrderedDual |ψ| z⁻ := by
    rw [← map_add, posPart_add_negPart]
  linarith

private lemma inf_add_le_add_inf_of_nonneg {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] {a b c : X}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : (a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c) := by
  rw [add_inf, inf_add, inf_add]
  exact le_inf (le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_right hb)))
    (le_inf (inf_le_right.trans (le_add_of_nonneg_left ha))
      (inf_le_right.trans (le_add_of_nonneg_right hc)))

private def truncIdeal {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] {u : X} (hu : 0 ≤ u) (w : X) (n : ℕ) :
    VectorLattice.PrincipalIdeal X u hu :=
  ⟨w⁺ ⊓ (n • u), n, Nat.cast_nonneg n, by
    rw [abs_of_nonneg (le_inf (posPart_nonneg w) (nsmul_nonneg hu n)), Nat.cast_smul_eq_nsmul]
    exact inf_le_right⟩

private lemma truncIdeal_nonneg {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {u : X} (hu : 0 ≤ u) (w : X) (n : ℕ) :
    0 ≤ truncIdeal hu w n :=
  VectorLattice.PrincipalIdeal.nonneg_iff.mpr (le_inf (posPart_nonneg w) (nsmul_nonneg hu n))

private noncomputable def coneExtIdeal {X : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {u : X} (hu : 0 ≤ u) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ) (w : X) : ℝ :=
  ⨆ n : ℕ, ψ (truncIdeal hu w n)

section ConeExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

private lemma truncIdeal_le_φ {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1) (w : X) (n : ℕ) : ψ (truncIdeal hu w n) ≤ φₐ w⁺ := by
  have hsub := hφₐ (w⁺ - (truncIdeal hu w n).1) (sub_nonneg.mpr inf_le_left)
  rw [map_sub] at hsub; exact (hψle _ (truncIdeal_nonneg hu w n)).trans (by linarith)

private lemma truncIdeal_bddAbove {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1) (w : X) :
    BddAbove (Set.range fun n : ℕ ↦ ψ (truncIdeal hu w n)) :=
  ⟨φₐ w⁺, by rintro _ ⟨n, rfl⟩; exact truncIdeal_le_φ hu φₐ hφₐ ψ hψle w n⟩

private lemma coneExtIdeal_nonneg {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z) (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1) (w : X) :
    0 ≤ coneExtIdeal hu ψ w :=
  (hψ0 _ (truncIdeal_nonneg hu w 0)).trans (le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle w) 0)

private lemma coneExtIdeal_add {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z) (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1)
    {w₁ w₂ : X} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    coneExtIdeal hu ψ (w₁ + w₂) = coneExtIdeal hu ψ w₁ + coneExtIdeal hu ψ w₂ := by
  have hmono := monotone_of_map_nonneg hψ0
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · have hle : truncIdeal hu (w₁ + w₂) n ≤ truncIdeal hu w₁ n + truncIdeal hu w₂ n := by
      change (w₁ + w₂)⁺ ⊓ (n • u) ≤ w₁⁺ ⊓ (n • u) + w₂⁺ ⊓ (n • u)
      rw [posPart_eq_self.mpr (add_nonneg hw₁ hw₂), posPart_eq_self.mpr hw₁,
        posPart_eq_self.mpr hw₂]
      exact inf_add_le_add_inf_of_nonneg hw₁ hw₂ (nsmul_nonneg hu n)
    have h1 := hmono hle; rw [map_add] at h1
    exact h1.trans (add_le_add (le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle w₁) n)
      (le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle w₂) n))
  · refine add_le_of_le_sub_right (ciSup_le fun m ↦ le_sub_iff_add_le.mpr ?_)
    rw [add_comm, ← le_sub_iff_add_le]; refine ciSup_le fun n ↦ ?_; rw [le_sub_iff_add_le, add_comm]
    have hle : truncIdeal hu w₁ m + truncIdeal hu w₂ n ≤ truncIdeal hu (w₁ + w₂) (m + n) := by
      change w₁⁺ ⊓ (m • u) + w₂⁺ ⊓ (n • u) ≤ (w₁ + w₂)⁺ ⊓ ((m + n) • u)
      rw [posPart_eq_self.mpr (add_nonneg hw₁ hw₂), posPart_eq_self.mpr hw₁,
        posPart_eq_self.mpr hw₂, add_nsmul]
      exact le_inf (add_le_add inf_le_left inf_le_left) (add_le_add inf_le_right inf_le_right)
    have h1 := hmono hle; rw [map_add] at h1
    exact h1.trans (le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle (w₁ + w₂)) (m + n))

private lemma coneExtIdeal_smul {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z) (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1)
    {c : ℝ} (hc : 0 ≤ c) {w : X} (hw : 0 ≤ w) :
    coneExtIdeal hu ψ (c • w) = c * coneExtIdeal hu ψ w := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have hz : ∀ n : ℕ, truncIdeal hu (0 : X) n = 0 := fun n ↦
      VectorLattice.PrincipalIdeal.ext (by simp [truncIdeal, nsmul_nonneg hu n])
    simp [coneExtIdeal, hz]
  · have hle_mul : ∀ {a : ℝ} (ha : 0 ≤ a) {v : X} (hv : 0 ≤ v),
        a * coneExtIdeal hu ψ v ≤ coneExtIdeal hu ψ (a • v) := fun {a} ha {v} hv ↦ by
      rcases ha.eq_or_lt with rfl | hapos
      · simpa using coneExtIdeal_nonneg hu φₐ hφₐ ψ hψ0 hψle 0
      · rw [← le_div_iff₀' hapos]; refine ciSup_le fun n ↦ ?_; rw [le_div_iff₀' hapos]
        obtain ⟨N, hN⟩ := exists_nat_ge (a * n)
        have htr : a • truncIdeal hu v n ≤ truncIdeal hu (a • v) N := by
          change OrderIso.smulRight (β := X) hapos (v⁺ ⊓ (n • u)) ≤ (a • v)⁺ ⊓ (N • u)
          rw [posPart_eq_self.mpr hv, posPart_eq_self.mpr (smul_nonneg hapos.le hv),
            OrderIso.map_inf]
          refine inf_le_inf_left _ ?_; change a • (n • u) ≤ N • u
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
          have hsub := smul_nonneg (sub_nonneg.mpr hN) hu; rwa [sub_smul, sub_nonneg] at hsub
        have htr' := (monotone_of_map_nonneg hψ0) htr; rw [map_smul, smul_eq_mul] at htr'
        exact htr'.trans (le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle (a • v)) N)
    refine le_antisymm ?_ (hle_mul hcpos.le hw)
    have hinv := hle_mul (inv_nonneg.mpr hcpos.le) (smul_nonneg hcpos.le hw)
    rw [smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at hinv
    exact (inv_mul_le_iff₀ hcpos).mp hinv

private lemma coneExtIdeal_eq_principalIdeal {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z) (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1)
    {z : VectorLattice.PrincipalIdeal X u hu} (hz : 0 ≤ z) : coneExtIdeal hu ψ z.1 = ψ z := by
  have hz1 : 0 ≤ z.1 := VectorLattice.PrincipalIdeal.nonneg_iff.mp hz
  obtain ⟨c, _, hc⟩ := z.2; obtain ⟨N, hN⟩ := exists_nat_ge c
  have hzu : z.1 ≤ N • u := (le_abs_self z.1).trans <| hc.trans <| by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; have h := smul_nonneg (sub_nonneg.mpr hN) hu
    rwa [sub_smul, sub_nonneg] at h
  have htrN : truncIdeal hu z.1 N = z := VectorLattice.PrincipalIdeal.ext <| by
    change z.1⁺ ⊓ (N • u) = z.1; rw [posPart_eq_self.mpr hz1, inf_eq_left.mpr hzu]
  refine le_antisymm (ciSup_le fun n ↦ (monotone_of_map_nonneg hψ0) ?_) ?_
  · change z.1⁺ ⊓ (n • u) ≤ z.1; rw [posPart_eq_self.mpr hz1]; exact inf_le_left
  · nth_rw 1 [← htrN]; exact le_ciSup (truncIdeal_bddAbove hu φₐ hφₐ ψ hψle z.1) N
end ConeExt

section ExtendSolid
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
  [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

private noncomputable def extendFromPrincipalIdeal {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z) (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1) : StrongDual ℝ X :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ coneExtIdeal hu ψ w⁺ - coneExtIdeal hu ψ w⁻
      map_add' := fun w₁ w₂ ↦ by
        have h : (w₁ + w₂)⁺ + (w₁⁻ + w₂⁻) = (w₁⁺ + w₂⁺) + (w₁ + w₂)⁻ :=
          sub_eq_sub_iff_add_eq_add.mp <| by
            rw [posPart_sub_negPart]
            conv_lhs => rw [← posPart_sub_negPart w₁, ← posPart_sub_negPart w₂]
            abel
        have hσ := congrArg (coneExtIdeal hu ψ) h
        rw [coneExtIdeal_add hu φₐ hφₐ ψ hψ0 hψle (posPart_nonneg _)
              (add_nonneg (negPart_nonneg w₁) (negPart_nonneg w₂)),
          coneExtIdeal_add hu φₐ hφₐ ψ hψ0 hψle (negPart_nonneg w₁) (negPart_nonneg w₂),
          coneExtIdeal_add hu φₐ hφₐ ψ hψ0 hψle
            (add_nonneg (posPart_nonneg w₁) (posPart_nonneg w₂)) (negPart_nonneg _),
          coneExtIdeal_add hu φₐ hφₐ ψ hψ0 hψle (posPart_nonneg w₁) (posPart_nonneg w₂)] at hσ
        linarith
      map_smul' := fun c w ↦ by
        have hpos {a : ℝ} (ha : 0 ≤ a) (z : X) : (a • z)⁺ = a • z⁺ := by
          rcases ha.eq_or_lt with rfl | hapos
          · simp
          · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
              ((OrderIso.smulRight (β := X) hapos).map_sup z 0).symm
        have hneg {a : ℝ} (ha : 0 ≤ a) (z : X) : (a • z)⁻ = a • z⁻ := by
          rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
        simp only [RingHom.id_apply, smul_eq_mul]; rcases le_total 0 c with hc | hc
        · rw [hpos hc, hneg hc, coneExtIdeal_smul hu φₐ hφₐ ψ hψ0 hψle hc (posPart_nonneg w),
            coneExtIdeal_smul hu φₐ hφₐ ψ hψ0 hψle hc (negPart_nonneg w), mul_sub]
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [show c • w = (-c) • (-w) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
            coneExtIdeal_smul hu φₐ hφₐ ψ hψ0 hψle hnc (negPart_nonneg w),
            coneExtIdeal_smul hu φₐ hφₐ ψ hψ0 hψle hnc (posPart_nonneg w)]; ring }
    ‖φₐ‖ fun w ↦ by
      change ‖coneExtIdeal hu ψ w⁺ - coneExtIdeal hu ψ w⁻‖ ≤ ‖φₐ‖ * ‖w‖
      have hp0 := coneExtIdeal_nonneg hu φₐ hφₐ ψ hψ0 hψle w⁺
      have hn0 := coneExtIdeal_nonneg hu φₐ hφₐ ψ hψ0 hψle w⁻
      have hle_φ {v : X} (hv : 0 ≤ v) : coneExtIdeal hu ψ v ≤ φₐ v := ciSup_le fun n ↦ by
        simpa [posPart_eq_self.mpr hv] using truncIdeal_le_φ hu φₐ hφₐ ψ hψle v n
      have hsum : coneExtIdeal hu ψ w⁺ + coneExtIdeal hu ψ w⁻ ≤ φₐ |w| := by
        rw [← posPart_add_negPart w, map_add]
        exact add_le_add (hle_φ (posPart_nonneg w)) (hle_φ (negPart_nonneg w))
      rw [Real.norm_eq_abs]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans <|
        (Real.le_norm_self _).trans <| (φₐ.le_opNorm |w|).trans_eq (by rw [norm_abs_eq_norm])

private lemma extendFromPrincipalIdeal_apply_principalIdeal {u : X} (hu : 0 ≤ u)
    (φₐ : StrongDual ℝ X) (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z)
    (ψ : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ) (hψ0 : ∀ z, 0 ≤ z → 0 ≤ ψ z)
    (hψle : ∀ z, 0 ≤ z → ψ z ≤ φₐ z.1) (z : VectorLattice.PrincipalIdeal X u hu) :
    extendFromPrincipalIdeal hu φₐ hφₐ ψ hψ0 hψle z.1 = ψ z := by
  change coneExtIdeal hu ψ z.1⁺ - coneExtIdeal hu ψ z.1⁻ = ψ z
  rw [← VectorLattice.PrincipalIdeal.val_posPart, ← VectorLattice.PrincipalIdeal.val_negPart,
    coneExtIdeal_eq_principalIdeal hu φₐ hφₐ ψ hψ0 hψle (posPart_nonneg z),
    coneExtIdeal_eq_principalIdeal hu φₐ hφₐ ψ hψ0 hψle (negPart_nonneg z),
    ← map_sub, posPart_sub_negPart]

private lemma sum_abs_extendFromPrincipalIdeal_le {u : X} (hu : 0 ≤ u) (φₐ : StrongDual ℝ X)
    (hφₐ : ∀ z : X, 0 ≤ z → 0 ≤ φₐ z) {m : ℕ}
    (ψ : Fin m → VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ)
    (hψ0 : ∀ j z, 0 ≤ z → 0 ≤ ψ j z)
    (hψsum : ∀ z, 0 ≤ z → ∑ j, ψ j z ≤ φₐ z.1) (v : X) :
    ∑ j, |extendFromPrincipalIdeal hu φₐ hφₐ (ψ j) (hψ0 j) (fun z hz ↦
      (Finset.single_le_sum (fun i _ ↦ hψ0 i z hz) (Finset.mem_univ j)).trans
        (hψsum z hz)) v| ≤ ‖φₐ‖ * ‖v‖ := by
  have hψle : ∀ j z, 0 ≤ z → ψ j z ≤ φₐ z.1 := fun j z hz ↦
    (Finset.single_le_sum (fun i _ ↦ hψ0 i z hz) (Finset.mem_univ j)).trans (hψsum z hz)
  have hsum_cone : ∀ {w : X}, 0 ≤ w → ∑ j, coneExtIdeal hu (ψ j) w ≤ φₐ w := fun {w} hw ↦ by
    have hrec : ∀ N : Fin m → ℕ, ∑ j, ψ j (truncIdeal hu w (N j)) ≤ φₐ w := fun N ↦ by
      let M : ℕ := Finset.univ.sup N
      have h1 : ∑ j, ψ j (truncIdeal hu w (N j)) ≤ ∑ j, ψ j (truncIdeal hu w M) :=
        Finset.sum_le_sum fun j _ ↦ monotone_of_map_nonneg (hψ0 j)
          (inf_le_inf_left _ (nsmul_le_nsmul_left hu (Finset.le_sup (Finset.mem_univ j))))
      have hle_w : (truncIdeal hu w M).1 ≤ w := by
        change w⁺ ⊓ (M • u) ≤ w; rw [posPart_eq_self.mpr hw]; exact inf_le_left
      have hsub := hφₐ (w - (truncIdeal hu w M).1) (sub_nonneg.mpr hle_w); rw [map_sub] at hsub
      exact h1.trans ((hψsum _ (truncIdeal_nonneg hu w M)).trans (by linarith))
    have hind : ∀ s : Finset (Fin m), ∀ rest : ℝ,
        (∀ N : Fin m → ℕ, (∑ j ∈ s, ψ j (truncIdeal hu w (N j))) + rest ≤ φₐ w) →
        (∑ j ∈ s, coneExtIdeal hu (ψ j) w) + rest ≤ φₐ w := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro rest h; simpa using h (fun _ ↦ 0)
      | @insert a s ha ih =>
          intro rest h; rw [Finset.sum_insert ha, add_assoc, add_left_comm]
          refine ih (coneExtIdeal hu (ψ a) w + rest) fun N ↦ ?_; rw [add_left_comm, ← add_assoc]
          have hsup_le : coneExtIdeal hu (ψ a) w ≤
              φₐ w - (∑ j ∈ s, ψ j (truncIdeal hu w (N j)) + rest) :=
            ciSup_le fun n ↦ le_sub_iff_add_le'.mpr <| by
              have hN' := h (Function.update N a n)
              rw [Finset.sum_insert ha, Function.update_self a n N] at hN'
              have heq_s : ∑ j ∈ s, ψ j (truncIdeal hu w (Function.update N a n j)) =
                  ∑ j ∈ s, ψ j (truncIdeal hu w (N j)) := Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (by rintro rfl; exact ha hj)]
              linarith [heq_s]
          linarith
    simpa using hind Finset.univ 0 fun N ↦ by simpa using hrec N
  have hterm : ∀ j, |extendFromPrincipalIdeal hu φₐ hφₐ (ψ j) (hψ0 j) (hψle j) v| ≤
      coneExtIdeal hu (ψ j) v⁺ + coneExtIdeal hu (ψ j) v⁻ := fun j ↦ by
    change |coneExtIdeal hu (ψ j) v⁺ - coneExtIdeal hu (ψ j) v⁻| ≤ _
    exact abs_le.mpr ⟨by linarith [coneExtIdeal_nonneg hu φₐ hφₐ (ψ j) (hψ0 j) (hψle j) v⁺,
        coneExtIdeal_nonneg hu φₐ hφₐ (ψ j) (hψ0 j) (hψle j) v⁻],
      by linarith [coneExtIdeal_nonneg hu φₐ hφₐ (ψ j) (hψ0 j) (hψle j) v⁺,
        coneExtIdeal_nonneg hu φₐ hφₐ (ψ j) (hψ0 j) (hψle j) v⁻]⟩
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (hsum_cone (posPart_nonneg v)) (hsum_cone (negPart_nonneg v))).trans ?_
  rw [← map_add, posPart_add_negPart]
  exact (Real.le_norm_self _).trans ((φₐ.le_opNorm |v|).trans_eq (by rw [norm_abs_eq_norm]))

end ExtendSolid
end DualAndPrincipalIdealExtension

section KeyInequality

private lemma eval_freeFunctionSpace_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (Φ : VectorLattice.LLexpr n) (f : Fin n → FreeFunctionSpace E)
    (x' : DualUnitBall E) : (Φ.eval f).1 x' = Φ.eval (fun k ↦ (f k).1 x') := by
  induction Φ <;> simp_all [smul_eq_mul]

private lemma eval_continuousMap_apply {K : Type*} [TopologicalSpace K]
    {n : ℕ} (Φ : VectorLattice.LLexpr n) (f : Fin n → C(K, ℝ)) (t : K) :
    (Φ.eval f) t = Φ.eval (fun k ↦ f k t) := by
  induction Φ <;> simp_all [smul_eq_mul]

private lemma pou_approx_integral_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    {n : ℕ} (Φ : VectorLattice.LLexpr n) (f_k : Fin n → C(K, ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (h : Fin m → C(K, ℝ)), (∀ j s, 0 ≤ h j s) ∧ (∀ s, ∑ j, h j s = 1) ∧
      ∫ s : K, |(Φ.eval f_k) s| ∂μ ≤
        ∑ j : Fin m, |Φ.eval (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ)| +
          2 * llexprLipBound Φ * η * ∫ _ : K, (1 : ℝ) ∂μ := by
  let U : K → Set K := fun t ↦ ⋂ k : Fin n, { s : K | |f_k k s - f_k k t| < η }
  have hU_open : ∀ t : K, IsOpen (U t) := fun t ↦ isOpen_iInter_of_finite fun k ↦
    isOpen_lt ((f_k k).continuous.sub continuous_const).abs continuous_const
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU_open fun t _ ↦
    Set.mem_iUnion.mpr ⟨t, Set.mem_iInter.mpr fun k ↦ by simp [hη]⟩
  let m : ℕ := F.card; let t : Fin m → K := fun j ↦ (F.equivFin.symm j).1
  let V : Fin m → Set K := fun j ↦ U (t j)
  have hV_cov : Set.univ ⊆ ⋃ j : Fin m, V j := fun s hs ↦ by
    obtain ⟨w, hwF, hws⟩ := Set.mem_iUnion₂.mp (hF hs)
    exact Set.mem_iUnion.mpr ⟨F.equivFin ⟨w, hwF⟩, by simpa [V, t] using hws⟩
  obtain ⟨h, hsub, hsum_one, h01, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun j ↦ hU_open (t j)) isCompact_univ hV_cov
  have hsum_pt : ∀ s : K, ∑ j : Fin m, h j s = 1 := fun s ↦ by simpa using hsum_one (Set.mem_univ s)
  have h_zero : ∀ j s, s ∉ V j → h j s = 0 := fun j s hs ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsub j hm)
  have hc_int : ∀ g : C(K, ℝ), Integrable g μ := fun g ↦
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let μj : Fin m → ℝ := fun j ↦ ∫ s : K, h j s ∂μ
  have hμj0 : ∀ j, 0 ≤ μj j := fun j ↦ integral_nonneg fun s ↦ (h01 j s).1
  have hμj_sum : ∑ j, μj j = ∫ _ : K, (1 : ℝ) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hc_int (h j)]; simp only [hsum_pt]
  have hstep : ∀ j : Fin m, ∫ s : K, h j s * |(Φ.eval f_k) s| ∂μ ≤
      |Φ.eval (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ)| + 2 * llexprLipBound Φ * η * μj j := by
    intro j
    have hpt1 : ∀ s : K, h j s * |(Φ.eval f_k) s| ≤
        (|(Φ.eval f_k) (t j)| + llexprLipBound Φ * η) * h j s := fun s ↦ by
      by_cases hs : s ∈ V j
      · have hlip := llexpr_abs_eval_sub_eval_le Φ hη.le fun k ↦ by
          simpa using ((Set.mem_iInter.mp hs) k).le
        rw [← eval_continuousMap_apply Φ f_k s, ← eval_continuousMap_apply Φ f_k (t j)] at hlip
        have htri : |(Φ.eval f_k) s| ≤ |(Φ.eval f_k) (t j)| + llexprLipBound Φ * η := by
          linarith [abs_sub_abs_le_abs_sub ((Φ.eval f_k) s) ((Φ.eval f_k) (t j))]
        exact (mul_le_mul_of_nonneg_left htri (h01 j s).1).trans_eq (mul_comm _ _)
      · rw [h_zero j s hs, zero_mul, mul_zero]
    have h1 : ∫ s : K, h j s * |(Φ.eval f_k) s| ∂μ ≤
        μj j * |(Φ.eval f_k) (t j)| + llexprLipBound Φ * η * μj j := by
      have hi := integral_mono (hc_int (h j * |Φ.eval f_k|)) ((hc_int (h j)).const_mul _) hpt1
      rw [integral_const_mul] at hi; exact hi.trans_eq (by dsimp [μj]; ring)
    have hcoeff : ∀ k : Fin n,
        |∫ s : K, (h j * f_k k) s ∂μ - μj j * f_k k (t j)| ≤ η * μj j := fun k ↦ by
      have hfn : (fun s : K ↦ h j s * (f_k k s - f_k k (t j))) =
          fun s : K ↦ (h j * f_k k) s - f_k k (t j) * h j s := by
        ext s; simp only [ContinuousMap.mul_apply]; ring
      rw [show ∫ s : K, (h j * f_k k) s ∂μ - μj j * f_k k (t j) =
          ∫ s : K, h j s * (f_k k s - f_k k (t j)) ∂μ by
        rw [hfn, integral_sub (hc_int (h j * f_k k)) ((hc_int (h j)).const_mul _),
          integral_const_mul]; dsimp [μj]; ring]
      have hpt_d : ∀ s : K, |h j s * (f_k k s - f_k k (t j))| ≤ η * h j s := fun s ↦ by
        rw [abs_mul, abs_of_nonneg (h01 j s).1]
        by_cases hs : s ∈ V j
        · exact (mul_le_mul_of_nonneg_left (by simpa using ((Set.mem_iInter.mp hs) k).le)
            (h01 j s).1).trans_eq (mul_comm _ _)
        · rw [h_zero j s hs, zero_mul, mul_zero]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (hc_int (h j * (f_k k - ContinuousMap.const K (f_k k (t j))))).abs
          ((hc_int (h j)).const_mul η) hpt_d).trans_eq (integral_const_mul η (h j))
    have hlip := llexpr_abs_eval_sub_eval_le Φ (mul_nonneg hη.le (hμj0 j)) hcoeff
    rw [show Φ.eval (fun k ↦ μj j * f_k k (t j)) = μj j * (Φ.eval f_k) (t j) by
      rw [eval_continuousMap_apply Φ f_k (t j)]
      exact llexpr_eval_smul_nonneg_real Φ (hμj0 j) (fun k ↦ f_k k (t j))] at hlip
    have hsub := abs_sub_abs_le_abs_sub (μj j * (Φ.eval f_k) (t j))
      (Φ.eval (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ))
    rw [abs_sub_comm, abs_mul, abs_of_nonneg (hμj0 j)] at hsub; linarith
  refine ⟨m, h, fun j s ↦ (h01 j s).1, hsum_pt, ?_⟩
  have hint_prod : ∀ j : Fin m, Integrable (fun s : K ↦ h j s * |(Φ.eval f_k) s|) μ :=
    fun j ↦ hc_int (h j * |Φ.eval f_k|)
  rw [show (fun s : K ↦ |(Φ.eval f_k) s|) = fun s ↦ ∑ j, h j s * |(Φ.eval f_k) s| by
      ext s; simp only [← Finset.sum_mul, hsum_pt s, one_mul],
    integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
  refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμj_sum]

private lemma norm_llexpr_eval_le_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (T : E →L[ℝ] X) (hTpos : 0 < ‖T‖) {n : ℕ} (Φ : VectorLattice.LLexpr n) (x : Fin n → E)
    (hu0 : ∑ k : Fin n, |T (x k)| ≠ 0) (hy0 : Φ.eval (T ∘ x) ≠ 0) :
    ‖Φ.eval (T ∘ x)‖ ≤ ‖T‖ * ‖Φ.eval (dualEval E ∘ x)‖ := by
  let u : X := ∑ k : Fin n, |T (x k)|
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let y_k : Fin n → VectorLattice.PrincipalIdeal X u hu := fun k ↦
    ⟨T (x k), 1, zero_le_one, by
      rw [one_smul]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (T (x j))) (Finset.mem_univ k)⟩
  let valHom : VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] X :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hy_val : (Φ.eval y_k).1 = Φ.eval (T ∘ x) :=
    llexpr_eval_hom_eq Φ valHom (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) y_k
  let y : X := Φ.eval (T ∘ x)
  obtain ⟨φ, hφ1, hφy⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy0); dsimp at hφy
  let ψ_ord : OrderedDual X := OrderedDual.toOrderedDual φ
  let φₐ : StrongDual ℝ X := OrderedDual.ofOrderedDual |ψ_ord|
  have hφₐ_norm : ‖φₐ‖ = 1 := by
    have h1 : ‖|ψ_ord|‖ = ‖ψ_ord‖ := norm_abs_eq_norm ψ_ord; simpa [φₐ, ψ_ord, hφ1] using h1
  have hφₐ_nonneg : ∀ w : X, 0 ≤ w → 0 ≤ φₐ w := fun w hw ↦
    OrderedDual.nonneg_iff.mp (abs_nonneg ψ_ord) w hw
  have hcomp_ideal : CompleteSpace (VectorLattice.PrincipalIdeal X u hu) :=
    VectorLattice.completeSpace_principalIdeal_of_completeSpace u hu
  let K := AMCharacter (VectorLattice.PrincipalIdeal X u hu) VectorLattice.PrincipalIdeal.unit
  let e := principalIdealEquivContinuousMap hu hu0
  have he_inf := principalIdealEquivContinuousMap_map_inf hu hu0
  have he_sup := principalIdealEquivContinuousMap_map_sup hu hu0
  have he_symm_nonneg : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ e.symm f := fun f hf ↦ by
    have hsup : e.symm (f ⊔ 0) = e.symm f ⊔ e.symm 0 := by
      apply e.injective; rw [e.apply_symm_apply, he_sup, e.apply_symm_apply, e.apply_symm_apply]
    rw [sup_eq_left.mpr hf, map_zero] at hsup; rw [hsup]; exact le_sup_right
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ φₐ ((e.symm f).1)
      map_add' := fun f g ↦ by simp [map_add], map_smul' := fun c f ↦ by simp [map_smul] }
  let _ : MeasurableSpace K := borel K; have hBorel : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, _, hμ⟩ := LinearMap.exists_regular_integral_eq L fun f hf ↦
    hφₐ_nonneg _ (VectorLattice.PrincipalIdeal.nonneg_iff.mp (he_symm_nonneg f hf))
  have hμ_fin : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  let f_k : Fin n → C(K, ℝ) := fun k ↦ e (y_k k)
  have hy_int : ‖y‖ ≤ ∫ s : K, |(Φ.eval f_k) s| ∂μ := by
    have he_eval : e (Φ.eval y_k) = Φ.eval f_k :=
      llexpr_eval_hom_eq Φ e.toLinearMap he_sup he_inf y_k
    have he_abs : e |Φ.eval y_k| = |Φ.eval f_k| := by rw [abs, he_sup, map_neg, he_eval, abs]
    have hL_abs : L |Φ.eval f_k| = φₐ |y| := by
      change φₐ ((e.symm |Φ.eval f_k|).1) = φₐ |y|
      rw [← he_abs, e.symm_apply_apply, VectorLattice.PrincipalIdeal.val_abs, hy_val]
    exact (hφy ▸ apply_le_orderedDual_abs_apply φ y).trans
      (hL_abs.symm.trans (hμ |Φ.eval f_k|).symm).le
  have hμ_one : ∫ _ : K, (1 : ℝ) ∂μ = φₐ u := by
    refine (hμ 1).trans ?_; change φₐ ((e.symm 1).1) = φₐ u
    rw [← principalIdealEquivContinuousMap_unit hu hu0, e.symm_apply_apply,
      VectorLattice.PrincipalIdeal.val_unit]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / (2 * (llexprLipBound Φ + 1) * (φₐ u + 1))
  have hφₐu0 : 0 ≤ φₐ u := hφₐ_nonneg u hu
  have hl0 : 0 ≤ llexprLipBound Φ := llexprLipBound_nonneg Φ
  obtain ⟨m, h, h0, hsum_pt, hint_bound⟩ :=
    pou_approx_integral_bound μ Φ f_k (by positivity : 0 < η)
  have hc_int : ∀ g : C(K, ℝ), Integrable g μ := fun g ↦
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let ψ : Fin m → VectorLattice.PrincipalIdeal X u hu →ₗ[ℝ] ℝ := fun j ↦
    { toFun := fun z ↦ ∫ s : K, (h j * e z) s ∂μ
      map_add' := fun z₁ z₂ ↦ by
        rw [show (fun s : K ↦ (h j * e (z₁ + z₂)) s) = fun s ↦ (h j * e z₁) s + (h j * e z₂) s by
          ext s; simp [map_add, mul_add]]
        exact integral_add (hc_int (h j * e z₁)) (hc_int (h j * e z₂))
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [show (fun s : K ↦ (h j * e (c • z)) s) = fun s ↦ c * (h j * e z) s by
          ext s; simp [map_smul, smul_eq_mul], integral_const_mul] }
  have hψ0 : ∀ j z, 0 ≤ z → 0 ≤ ψ j z := fun j z hz ↦ by
    have he0 : 0 ≤ e z := le_sup_left.trans_eq (by rw [← map_zero e, ← he_sup, sup_eq_right.mpr hz])
    exact integral_nonneg fun s ↦ mul_nonneg (h0 j s) (he0 s)
  have hψsum : ∀ z, 0 ≤ z → ∑ j, ψ j z ≤ φₐ z.1 := fun z _ ↦ by
    rw [show ∑ j, ψ j z = ∫ s : K, ∑ j, (h j * e z) s ∂μ from
        (integral_finsetSum Finset.univ fun j _ ↦ hc_int (h j * e z)).symm,
      show (fun s : K ↦ ∑ j, (h j * e z) s) = fun s ↦ (e z) s by
        ext s; simp only [ContinuousMap.mul_apply, ← Finset.sum_mul, hsum_pt s, one_mul]]
    have he_val : L (e z) = φₐ z.1 := by
      change φₐ ((e.symm (e z)).1) = φₐ z.1; rw [e.symm_apply_apply]
    exact ((hμ (e z)).trans he_val).le
  let ψext : Fin m → StrongDual ℝ X := fun j ↦
    extendFromPrincipalIdeal hu φₐ hφₐ_nonneg (ψ j) (hψ0 j)
      (fun z hz ↦ (Finset.single_le_sum (fun i _ ↦ hψ0 i z hz) (Finset.mem_univ j)).trans
        (hψsum z hz))
  have hψext_sum : ∀ v : X, ∑ j, |ψext j v| ≤ ‖v‖ := fun v ↦
    (sum_abs_extendFromPrincipalIdeal_le hu φₐ hφₐ_nonneg ψ hψ0 hψsum v).trans_eq
      (by rw [hφₐ_norm, one_mul])
  let x'_strong : Fin m → StrongDual ℝ E := fun j ↦ ‖T‖⁻¹ • ((ψext j).comp T)
  have hx'_sum : ∀ v : E, ‖v‖ ≤ 1 → ∑ j, |x'_strong j v| ≤ 1 := fun v hv ↦ by
    have hterm : ∀ j, |x'_strong j v| = ‖T‖⁻¹ * |ψext j (T v)| := fun j ↦ by
      simp [x'_strong, abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
    simp_rw [hterm, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((hψext_sum (T v)).trans (T.le_opNorm v))
      (inv_nonneg.mpr hTpos.le)).trans ?_
    rwa [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
  let z : Fin m → DualUnitBall E := fun j ↦ ⟨StrongDual.toWeakDual (x'_strong j),
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]; by_cases hv0 : v = 0
      · simp [hv0]
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos),
            inv_mul_cancel₀ hvpos.ne']
        have hsingle := (Finset.single_le_sum (fun i _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans (hx'_sum _ hunit)
        change |x'_strong j v| ≤ ‖v‖
        rw [show x'_strong j v = ‖v‖ * x'_strong j (‖v‖⁻¹ • v) by
            rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul],
          abs_mul, abs_of_pos hvpos]
        exact mul_le_of_le_one_right hvpos.le hsingle⟩
  have hmain_sum : ∑ j, |Φ.eval (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ)| ≤
      ‖T‖ * ‖Φ.eval (dualEval E ∘ x)‖ := by
    have hscale : ∀ j, |Φ.eval (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ)| =
        ‖T‖ * |(Φ.eval (dualEval E ∘ x)).1 (z j)| := fun j ↦ by
      have harg : (fun k ↦ ∫ s : K, (h j * f_k k) s ∂μ) =
          fun k ↦ ‖T‖ * (dualEval E (x k)).1 (z j) := by
        ext k; change ψ j (y_k k) = _
        rw [← extendFromPrincipalIdeal_apply_principalIdeal hu φₐ hφₐ_nonneg (ψ j)
          (hψ0 j) _ (y_k k)]
        change ψext j (T (x k)) = ‖T‖ * (‖T‖⁻¹ * ψext j (T (x k)))
        rw [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul]
      rw [harg, llexpr_eval_smul_nonneg_real Φ hTpos.le, abs_mul, abs_of_pos hTpos,
        eval_freeFunctionSpace_apply Φ (dualEval E ∘ x) (z j)]; rfl
    simp_rw [hscale, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (FreeFunctionSpace.sum_abs_apply_le_norm (Φ.eval (dualEval E ∘ x)) hx'_sum) hTpos.le
  have herr_lt : 2 * llexprLipBound Φ * η * φₐ u < ε := by
    have hden : 0 < 2 * (llexprLipBound Φ + 1) * (φₐ u + 1) := by positivity
    rw [show 2 * llexprLipBound Φ * η * φₐ u =
        ε * ((2 * llexprLipBound Φ * φₐ u) / (2 * (llexprLipBound Φ + 1) * (φₐ u + 1))) by
      dsimp only [η]; ring]
    exact (mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by nlinarith)) hε).trans_eq (mul_one ε)
  rw [hμ_one] at hint_bound; change ‖y‖ ≤ ‖T‖ * ‖Φ.eval (dualEval E ∘ x)‖ + ε; linarith

private lemma norm_llexpr_eval_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (T : E →L[ℝ] X) {n : ℕ} (Φ : VectorLattice.LLexpr n) (x : Fin n → E) :
    ‖Φ.eval (T ∘ x)‖ ≤ ‖T‖ * ‖Φ.eval (dualEval E ∘ x)‖ := by
  by_cases hT0 : ‖T‖ = 0
  · rw [show T ∘ x = fun _ ↦ (0 : X) from funext fun k ↦ by simp [norm_eq_zero.mp hT0],
      llexpr_eval_const_zero, norm_zero, hT0, zero_mul]
  have hTpos : 0 < ‖T‖ := (norm_nonneg T).lt_of_ne' hT0
  by_cases hu0 : ∑ k : Fin n, |T (x k)| = 0
  · have hxk0 : ∀ k : Fin n, T (x k) = 0 := fun k ↦ by
      have habs0 : |T (x k)| = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (T (x j))) (Finset.mem_univ k)).trans_eq hu0)
        (abs_nonneg _)
      exact le_antisymm ((le_abs_self _).trans_eq habs0)
        (neg_nonpos.mp ((neg_le_abs _).trans_eq habs0))
    rw [show T ∘ x = fun _ ↦ (0 : X) from funext hxk0, llexpr_eval_const_zero, norm_zero]
    exact mul_nonneg hTpos.le (norm_nonneg _)
  by_cases hy0 : Φ.eval (T ∘ x) = 0
  · rw [hy0, norm_zero]; exact mul_nonneg hTpos.le (norm_nonneg _)
  exact norm_llexpr_eval_le_pos T hTpos Φ x hu0 hy0

end KeyInequality

section Lifting
private noncomputable abbrev fblSublattice (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (VectorLattice.sublatticeClosure (Set.range (dualEval E)) :
    VectorLattice.VectorSublattice (FreeFunctionSpace E)).toSubmodule

private lemma eval_sumElim {E Z : Type*} [AddCommGroup Z] [Lattice Z] [Module ℝ Z] {n₁ n₂ : ℕ}
    (Φ₁ : VectorLattice.LLexpr n₁) (Φ₂ : VectorLattice.LLexpr n₂) (g : E → Z)
    (x₁ : Fin n₁ → E) (x₂ : Fin n₂ → E) :
    (Φ₁.mapVars (Fin.castAdd n₂)).eval (g ∘ Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) =
        Φ₁.eval (g ∘ x₁) ∧
      (Φ₂.mapVars (Fin.natAdd n₁)).eval (g ∘ Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) =
        Φ₂.eval (g ∘ x₂) :=
  ⟨by rw [VectorLattice.LLexpr.eval_mapVars]; congr 1; ext i; simp,
    by rw [VectorLattice.LLexpr.eval_mapVars]; congr 1; ext i; simp⟩

section SublatticeHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

private lemma llexpr_eval_T_eq_of_dualEval_eq (T : E →L[ℝ] X) {n₁ n₂ : ℕ}
    (Φ₁ : VectorLattice.LLexpr n₁) (Φ₂ : VectorLattice.LLexpr n₂) (x₁ : Fin n₁ → E)
    (x₂ : Fin n₂ → E) (h : Φ₁.eval (dualEval E ∘ x₁) = Φ₂.eval (dualEval E ∘ x₂)) :
    Φ₁.eval (T ∘ x₁) = Φ₂.eval (T ∘ x₂) := by
  have hT := eval_sumElim Φ₁ Φ₂ T x₁ x₂; have hd := eval_sumElim Φ₁ Φ₂ (dualEval E) x₁ x₂
  have hnorm := norm_llexpr_eval_le T
    ((Φ₁.mapVars (Fin.castAdd n₂)).sub (Φ₂.mapVars (Fin.natAdd n₁)))
    (Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm)
  rw [VectorLattice.LLexpr.eval_sub, VectorLattice.LLexpr.eval_sub, hT.1, hT.2, hd.1, hd.2, h,
    sub_self, norm_zero, mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

private lemma exists_llexpr_of_mem_sublatticeClosure {w : FreeFunctionSpace E}
    (hw : w ∈ VectorLattice.sublatticeClosure (Set.range (dualEval E))) :
    ∃ (n : ℕ) (Φ : VectorLattice.LLexpr n) (x : Fin n → E), Φ.eval (dualEval E ∘ x) = w := by
  obtain ⟨n, Φ, y, hy, hyw⟩ := VectorLattice.mem_sublatticeClosure_iff_exists_llexpr.mp hw
  choose x hx using hy; exact ⟨n, Φ, x, by rwa [show dualEval E ∘ x = y from funext hx]⟩

private noncomputable def sublatticeLiftFun (T : E →L[ℝ] X) (w : fblSublattice E) : X :=
  let h := exists_llexpr_of_mem_sublatticeClosure w.2
  h.choose_spec.choose.eval (T ∘ h.choose_spec.choose_spec.choose)

private lemma sublatticeLiftFun_eq (T : E →L[ℝ] X) {w : fblSublattice E} {n : ℕ}
    (Φ : VectorLattice.LLexpr n) (x : Fin n → E) (hw : Φ.eval (dualEval E ∘ x) = w.1) :
    sublatticeLiftFun T w = Φ.eval (T ∘ x) :=
  llexpr_eval_T_eq_of_dualEval_eq T _ Φ _ x
    ((exists_llexpr_of_mem_sublatticeClosure w.2).choose_spec.choose_spec.choose_spec.trans hw.symm)

private lemma sublatticeLiftFun_binOp (T : E →L[ℝ] X)
    (op : ∀ {n : ℕ}, VectorLattice.LLexpr n → VectorLattice.LLexpr n → VectorLattice.LLexpr n)
    (f₀ : FreeFunctionSpace E → FreeFunctionSpace E → FreeFunctionSpace E) (fX : X → X → X)
    (hop₀ : ∀ {n : ℕ} (Φ₁ Φ₂ : VectorLattice.LLexpr n) (z : Fin n → FreeFunctionSpace E),
      (op Φ₁ Φ₂).eval z = f₀ (Φ₁.eval z) (Φ₂.eval z))
    (hopX : ∀ {n : ℕ} (Φ₁ Φ₂ : VectorLattice.LLexpr n) (z : Fin n → X),
      (op Φ₁ Φ₂).eval z = fX (Φ₁.eval z) (Φ₂.eval z))
    (w₁ w₂ w₁₂ : fblSublattice E) (hw₁₂ : w₁₂.1 = f₀ w₁.1 w₂.1) :
    sublatticeLiftFun T w₁₂ = fX (sublatticeLiftFun T w₁) (sublatticeLiftFun T w₂) := by
  obtain ⟨n₁, Φ₁, x₁, hx₁⟩ := exists_llexpr_of_mem_sublatticeClosure w₁.2
  obtain ⟨n₂, Φ₂, x₂, hx₂⟩ := exists_llexpr_of_mem_sublatticeClosure w₂.2
  let x : Fin (n₁ + n₂) → E := Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm
  let Ψ := op (Φ₁.mapVars (Fin.castAdd n₂)) (Φ₂.mapVars (Fin.natAdd n₁))
  have hd := eval_sumElim Φ₁ Φ₂ (dualEval E) x₁ x₂; have hT := eval_sumElim Φ₁ Φ₂ T x₁ x₂
  rw [sublatticeLiftFun_eq T Ψ x (by dsimp [Ψ]; rw [hop₀, hd.1, hd.2, hx₁, hx₂, hw₁₂]),
    show Ψ.eval (T ∘ x) = fX (Φ₁.eval (T ∘ x₁)) (Φ₂.eval (T ∘ x₂)) by
      dsimp [Ψ]; rw [hopX, hT.1, hT.2],
    sublatticeLiftFun_eq T Φ₁ x₁ hx₁, sublatticeLiftFun_eq T Φ₂ x₂ hx₂]

private noncomputable def sublatticeLift (T : E →L[ℝ] X) : fblSublattice E →ₗ[ℝ] X where
  toFun := sublatticeLiftFun T
  map_add' w₁ w₂ := sublatticeLiftFun_binOp T .add (· + ·) (· + ·)
    (fun Φ₁ Φ₂ z ↦ VectorLattice.LLexpr.eval_add z Φ₁ Φ₂)
    (fun Φ₁ Φ₂ z ↦ VectorLattice.LLexpr.eval_add z Φ₁ Φ₂) w₁ w₂ (w₁ + w₂) rfl
  map_smul' c w := by
    obtain ⟨n, Φ, x, hx⟩ := exists_llexpr_of_mem_sublatticeClosure w.2
    simp only [RingHom.id_apply]
    rw [sublatticeLiftFun_eq T (.smul c Φ) x (by simp [hx]), VectorLattice.LLexpr.eval_smul,
      sublatticeLiftFun_eq T Φ x hx]

variable (E) in
private noncomputable def sublatticeIncl : fblSublattice E →ₗ[ℝ] FBL E where
  toFun w := ⟨w.1, subset_closure w.2⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
variable (E) in
private lemma denseRange_sublatticeIncl : DenseRange (sublatticeIncl E) := by
  rw [DenseRange, dense_iff_closure_eq]; ext u
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨w, hw_mem, hwu⟩ := Metric.mem_closure_iff.mp u.2 ε hε
  exact ⟨sublatticeIncl E ⟨w, hw_mem⟩, ⟨⟨w, hw_mem⟩, rfl⟩, hwu⟩
end SublatticeHelpers

namespace FBL
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Canonical continuous linear lattice extension $\hat{T} : \mathrm{FBL}[E] \to X$ of a
bounded linear operator `T : E →L[ℝ] X` into any Banach lattice `X`. -/
@[no_expose] noncomputable def lift (T : E →L[ℝ] X) : FBL E →L[ℝ] X :=
  (sublatticeLift T).extendOfNorm (sublatticeIncl E)

private lemma sublatticeLift_norm_bound (T : E →L[ℝ] X) (w : fblSublattice E) :
    ‖sublatticeLift T w‖ ≤ ‖T‖ * ‖sublatticeIncl E w‖ := by
  obtain ⟨n, Φ, x, hx⟩ := exists_llexpr_of_mem_sublatticeClosure w.2
  change ‖sublatticeLiftFun T w‖ ≤ _
  rw [sublatticeLiftFun_eq T Φ x hx, show ‖sublatticeIncl E w‖ = ‖Φ.eval (dualEval E ∘ x)‖ by
    rw [← FBL.norm_val]; change ‖w.1‖ = _; rw [hx]]
  exact norm_llexpr_eval_le T Φ x

/-- `FBL.lift T` extends `T` along `FBL.of E`: `FBL.lift T (FBL.of E x) = T x`. -/
@[simp] theorem lift_of (T : E →L[ℝ] X) (x : E) : FBL.lift T (FBL.of E x) = T x := by
  let w : fblSublattice E := ⟨dualEval E x, VectorLattice.subset_sublatticeClosure _ ⟨x, rfl⟩⟩
  have h1 : FBL.lift T (sublatticeIncl E w) = sublatticeLift T w :=
    LinearMap.extendOfNorm_eq (denseRange_sublatticeIncl E) ⟨‖T‖, sublatticeLift_norm_bound T⟩ w
  exact (show FBL.of E x = sublatticeIncl E w from rfl) ▸
    h1.trans (sublatticeLiftFun_eq T (.var (0 : Fin 1)) (fun _ ↦ x) rfl)

/-- `FBL.lift T` preserves binary suprema `⊔`. -/
@[simp] theorem lift_map_sup (T : E →L[ℝ] X) (u v : FBL E) :
    FBL.lift T (u ⊔ v) = FBL.lift T u ⊔ FBL.lift T v := by
  have heq : Set.EqOn (fun p : FBL E × FBL E ↦ FBL.lift T (p.1 ⊔ p.2))
      (fun p : FBL E × FBL E ↦ FBL.lift T p.1 ⊔ FBL.lift T p.2)
      (Set.range (sublatticeIncl E) ×ˢ Set.range (sublatticeIncl E)) := by
    rintro ⟨_, _⟩ ⟨⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
    let w₁₂ : fblSublattice E := ⟨w₁.1 ⊔ w₂.1, VectorLattice.VectorSublattice.sup_mem w₁.2 w₂.2⟩
    have hext : ∀ w, FBL.lift T (sublatticeIncl E w) = sublatticeLift T w := fun w ↦
      LinearMap.extendOfNorm_eq (denseRange_sublatticeIncl E) ⟨‖T‖, sublatticeLift_norm_bound T⟩ w
    dsimp only; rw [show sublatticeIncl E w₁ ⊔ sublatticeIncl E w₂ = sublatticeIncl E w₁₂ from rfl,
      hext w₁₂, hext w₁, hext w₂]
    exact sublatticeLiftFun_binOp T .sup (· ⊔ ·) (· ⊔ ·)
      (fun Φ₁ Φ₂ z ↦ VectorLattice.LLexpr.eval_sup z Φ₁ Φ₂)
      (fun Φ₁ Φ₂ z ↦ VectorLattice.LLexpr.eval_sup z Φ₁ Φ₂) w₁ w₂ w₁₂ rfl
  exact congrArg (fun f : FBL E × FBL E → X ↦ f (u, v)) <| Continuous.ext_on
    (Dense.prod (denseRange_sublatticeIncl E) (denseRange_sublatticeIncl E))
    ((FBL.lift T).continuous.comp continuous_sup)
    (((FBL.lift T).continuous.comp continuous_fst).sup
      ((FBL.lift T).continuous.comp continuous_snd)) heq

/-- `FBL.lift T` preserves binary infima `⊓`. -/
@[simp] theorem lift_map_inf (T : E →L[ℝ] X) (u v : FBL E) :
    FBL.lift T (u ⊓ v) = FBL.lift T u ⊓ FBL.lift T v :=
  map_inf_of_map_sup (FBL.lift T).toLinearMap (lift_map_sup T) u v

/-- `FBL.lift T` has the exact same operator norm as `T`: `‖FBL.lift T‖ = ‖T‖`. -/
@[simp] theorem norm_lift (T : E →L[ℝ] X) : ‖FBL.lift T‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.opNorm_extendOfNorm_le (denseRange_sublatticeIncl E)
    (norm_nonneg T) (sublatticeLift_norm_bound T))
    (T.opNorm_le_bound (norm_nonneg (FBL.lift T)) fun x ↦ ?_)
  calc ‖T x‖ = ‖FBL.lift T (FBL.of E x)‖ := by rw [lift_of]
    _ ≤ ‖FBL.lift T‖ * ‖FBL.of E x‖ := (FBL.lift T).le_opNorm _
    _ = ‖FBL.lift T‖ * ‖x‖ := by rw [(FBL.of E).norm_map]

private lemma eq_lift_of_continuous (T : E →L[ℝ] X) (That : FBL E →L[ℝ] X)
    (hsup : ∀ u v : FBL E, That (u ⊔ v) = That u ⊔ That v)
    (hinf : ∀ u v : FBL E, That (u ⊓ v) = That u ⊓ That v)
    (hof : ∀ x : E, That (FBL.of E x) = T x) : That = FBL.lift T := by
  have heq_sub : Set.EqOn That (FBL.lift T) (Set.range (sublatticeIncl E)) := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨n, Φ, x, hx⟩ := exists_llexpr_of_mem_sublatticeClosure w.2
    have hinc : sublatticeIncl E w = Φ.eval (fun k ↦ FBL.of E (x k)) := by
      apply FBL.ext_val
      let hvalHom : FBL E →ₗ[ℝ] FreeFunctionSpace E :=
        { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      change hvalHom (sublatticeIncl E w) = hvalHom (Φ.eval (fun k ↦ FBL.of E (x k)))
      rw [llexpr_eval_hom_eq Φ hvalHom (fun _ _ ↦ FBL.val_sup _ _) (fun _ _ ↦ FBL.val_inf _ _)]
      change w.1 = Φ.eval (dualEval E ∘ x); exact hx.symm
    rw [hinc]; change That.toLinearMap (Φ.eval _) = (FBL.lift T).toLinearMap (Φ.eval _)
    rw [llexpr_eval_hom_eq Φ That.toLinearMap hsup hinf,
      llexpr_eval_hom_eq Φ (FBL.lift T).toLinearMap (lift_map_sup T) (lift_map_inf T),
      show (That.toLinearMap ∘ fun k ↦ FBL.of E (x k)) = T ∘ x from funext fun k ↦ hof (x k),
      show ((FBL.lift T).toLinearMap ∘ fun k ↦ FBL.of E (x k)) = T ∘ x from
        funext fun k ↦ lift_of T (x k)]
  exact ContinuousLinearMap.ext fun u ↦ congrFun
    (Continuous.ext_on (denseRange_sublatticeIncl E) That.continuous (FBL.lift T).continuous
      heq_sub) u

/-- **Universal property of $\mathrm{FBL}[E]$**: for every Banach lattice `X` and every
bounded linear operator `T : E →L[ℝ] X`, there exists a unique continuous linear lattice
homomorphism `That : FBL E →L[ℝ] X` satisfying `‖That‖ = ‖T‖` and `That (FBL.of E x) = T x`
for all `x : E`. -/
theorem exists_unique_lift (T : E →L[ℝ] X) :
    ∃! That : FBL E →L[ℝ] X,
      (∀ u v : FBL E, That (u ⊔ v) = That u ⊔ That v) ∧
      (∀ u v : FBL E, That (u ⊓ v) = That u ⊓ That v) ∧
      ‖That‖ = ‖T‖ ∧ ∀ x : E, That (FBL.of E x) = T x :=
  ⟨FBL.lift T, ⟨lift_map_sup T, lift_map_inf T, norm_lift T, lift_of T⟩,
    fun That ⟨hsup, hinf, _, hof⟩ ↦ eq_lift_of_continuous T That hsup hinf hof⟩

/-- Algebraic universal property of $\mathrm{FBL}[E]$: by automatic continuity of positive linear
operators between Banach lattices, `(FBL.lift T).toLinearMap` is unique among all linear lattice
homomorphisms `FBL E →ₗ[ℝ] X` extending `T` without assuming continuity or norm preservation. -/
theorem exists_unique_linear_lift (T : E →L[ℝ] X) :
    ∃! That : FBL E →ₗ[ℝ] X,
      (∀ u v : FBL E, That (u ⊔ v) = That u ⊔ That v) ∧
      (∀ u v : FBL E, That (u ⊓ v) = That u ⊓ That v) ∧
      ∀ x : E, That (FBL.of E x) = T x := by
  refine ⟨(FBL.lift T).toLinearMap, ⟨lift_map_sup T, lift_map_inf T, lift_of T⟩, ?_⟩
  rintro That ⟨hsup, hinf, hof⟩
  have hcont : Continuous That := LinearMap.continuous_of_nonneg That fun u hu ↦ by
    have h0 := hsup u 0; rw [sup_eq_left.mpr hu, map_zero] at h0; rw [h0]; exact le_sup_right
  exact congrArg ContinuousLinearMap.toLinearMap
    (eq_lift_of_continuous T ⟨That, hcont⟩ hsup hinf hof)

end FBL
end Lifting
end UniversalProperty

/-! ### 6. Concrete Non-Vacuity Benchmarks on $\mathbb{R}$ and $\mathbb{R}^2$ -/

section Witnesses

/-- Concrete non-vacuity benchmark on `E = ℝ`: `FBL.of ℝ` is an isometry, `FBL ℝ` is
nontrivial, and lifting `id : ℝ →L[ℝ] ℝ` yields the unique norm-`1` continuous linear lattice
retraction `That : FBL ℝ →L[ℝ] ℝ`. -/
theorem witness_fbl_real :
    ‖FBL.of ℝ (-3 : ℝ)‖ = 3 ∧ FBL.of ℝ (1 : ℝ) ≠ FBL.of ℝ 0 ∧
      ∃! That : FBL ℝ →L[ℝ] ℝ, (∀ u v : FBL ℝ, That (u ⊔ v) = That u ⊔ That v) ∧
        (∀ u v : FBL ℝ, That (u ⊓ v) = That u ⊓ That v) ∧
        ‖That‖ = 1 ∧ ∀ r : ℝ, That (FBL.of ℝ r) = r :=
  ⟨by rw [(FBL.of ℝ).norm_map, Real.norm_eq_abs]; norm_num,
    fun h ↦ by have := (FBL.of ℝ).injective h; norm_num at this,
    by simpa using FBL.exists_unique_lift (ContinuousLinearMap.id ℝ ℝ)⟩

/-- Concrete non-vacuity benchmark on `E = Fin 2 → ℝ`: `FBL.of (Fin 2 → ℝ)` is an isometry,
does not itself preserve `⊔` (confirming `FBL (Fin 2 → ℝ)` does not collapse to `Fin 2 → ℝ`),
and lifting `id : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` yields the unique norm-`1` lattice homomorphism
retraction collapsing `FBL.of _ ![1, 0] ⊔ FBL.of _ ![0, 2]` back to `![1, 2]`. -/
theorem witness_fbl_fin_two :
    ‖FBL.of (Fin 2 → ℝ) ![3, -4]‖ = 4 ∧
      FBL.of (Fin 2 → ℝ) (![1, 0] ⊔ ![0, 2]) ≠
        FBL.of (Fin 2 → ℝ) ![1, 0] ⊔ FBL.of (Fin 2 → ℝ) ![0, 2] ∧
      ∃ That : FBL (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        (∀ u v, That (u ⊔ v) = That u ⊔ That v) ∧ (∀ u v, That (u ⊓ v) = That u ⊓ That v) ∧
        ‖That‖ = 1 ∧ (∀ x, That (FBL.of (Fin 2 → ℝ) x) = x) ∧
        That (FBL.of (Fin 2 → ℝ) ![1, 0] ⊔ FBL.of (Fin 2 → ℝ) ![0, 2]) = ![1, 2] := by
  have hnorm : ‖FBL.of (Fin 2 → ℝ) ![3, -4]‖ = 4 := by
    rw [(FBL.of (Fin 2 → ℝ)).norm_map, Pi.norm_def]; simp [Fin.univ_succ]; norm_num
  have hnot_sup : FBL.of (Fin 2 → ℝ) (![1, 0] ⊔ ![0, 2]) ≠
      FBL.of (Fin 2 → ℝ) ![1, 0] ⊔ FBL.of (Fin 2 → ℝ) ![0, 2] := fun h ↦ by
    let g : StrongDual ℝ (Fin 2 → ℝ) :=
      (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0 -
        (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
    have hg1 : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul, Real.norm_eq_abs, show g v = (1 / 2 : ℝ) * (v 0 - v 1) by simp [g]; ring,
        abs_mul, abs_of_pos (by norm_num)]
      have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      linarith [abs_sub (v 0) (v 1)]
    let x' : DualUnitBall (Fin 2 → ℝ) := ⟨StrongDual.toWeakDual g, by simpa using hg1⟩
    have heval := congrArg (fun f : FBL (Fin 2 → ℝ) ↦ f x') h
    rw [show (![1, 0] ⊔ ![0, 2] : Fin 2 → ℝ) = ![1, 2] by ext i; fin_cases i <;> simp,
      FBL.of_apply, show (FBL.of (Fin 2 → ℝ) ![1, 0] ⊔ FBL.of (Fin 2 → ℝ) ![0, 2]) x' =
        max (g ![1, 0]) (g ![0, 2]) from rfl] at heval
    change g ![1, 2] = max (g ![1, 0]) (g ![0, 2]) at heval; simp [g] at heval; norm_num at heval
  let That := FBL.lift (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
  exact ⟨hnorm, hnot_sup, That, FBL.lift_map_sup _, FBL.lift_map_inf _,
    by dsimp [That]; rw [FBL.norm_lift, ContinuousLinearMap.norm_id], fun x ↦ FBL.lift_of _ x,
    by dsimp [That]; rw [FBL.lift_map_sup, FBL.lift_of, FBL.lift_of]; ext i; fin_cases i <;> simp⟩

end Witnesses
end BanachLattice

end Papers.arxiv_2608_07388
