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

public import Mathlib.Algebra.DirectSum.Decomposition
public import Papers.arxiv_2606_06403.CongruenceShells
public import Papers.arxiv_2606_06403.DiracSphereSpaces

import PaperLib.Geometry.IndexTheory.SphereThreeDirac.Weights
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Lens-Space Dirac Weight Decompositions and Character Formula (`arXiv:2606.06403`)

This module develops the `T²` and `Spin(2)` weight decompositions of `DiracEigenspacePlus p q k`
and `DiracEigenspaceMinus p q k` on `L(p, q) = S³ / ℤ_p` for odd `p` (standard Lean axioms),
defines `torusWeightSpace` and `torusBivarChar`, proves the weight decomposition theorems
(`diracEigenspacePlus_weight_decomposition`, `diracEigenspaceMinus_weight_decomposition`), proves
the spin-Fourier character formula (`spin_fourier_character_formula`, `§2.2–2.3`) matching
`shellCharPos`/`Neg`/`Diff`, `shellRedDiff`, and `bivarShellCharPos`/`Neg`/`Diff`, proves
`diracEigenspaces_spin_cover_target`, and verifies the `L(25, 4)`/`L(25, 9)` homotopy-equivalence
congruences (`L25_homotopy_equivalence_congruence`, `§6.1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Complex SphereThreeDirac
open _root_.LaurentPolynomial
open PaperLib
open PaperLib.LaurentPolynomial
/-! ### 3. `T²` and `Spin(2)` weight decompositions and bivariate characters (`§2.2–2.3`) -/

/-- `(a₁, a₂)`-weight subspace of a complex `CoordTorus2`-representation `ρ`. -/
def torusWeightSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) (a₁ a₂ : ℤ) : Submodule ℂ E where
  carrier := { v : E | ∀ u v' : Circle, ρ (u, v') v = ((u : ℂ) ^ a₁ * (v' : ℂ) ^ a₂) • v }
  zero_mem' u v' := by simp
  add_mem' {x y} hx hy u v' := by simp [map_add, hx u v', hy u v', smul_add]
  smul_mem' c {x} hx u v' := by rw [map_smul, hx u v', smul_comm]

theorem torusWeightSpace_def {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) (a₁ a₂ : ℤ) :
    torusWeightSpace ρ a₁ a₂ =
      { carrier := { v : E | ∀ u v' : Circle, ρ (u, v') v = ((u : ℂ) ^ a₁ * (v' : ℂ) ^ a₂) • v }
        zero_mem' := fun u v' ↦ by simp
        add_mem' := fun hx hy u v' ↦ by simp [map_add, hx u v', hy u v', smul_add]
        smul_mem' := fun c _ hx u v' ↦ by rw [map_smul, hx u v', smul_comm] } := (rfl)

theorem mem_torusWeightSpace_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) (a₁ a₂ : ℤ) (v : E) :
    v ∈ torusWeightSpace ρ a₁ a₂ ↔
      ∀ u v' : Circle, ρ (u, v') v = ((u : ℂ) ^ a₁ * (v' : ℂ) ^ a₂) • v := Iff.rfl

private theorem circle_zpow_ne_one_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    ∃ u : Circle, (u : ℂ) ^ c ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / (c : ℝ)), ?_⟩
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [← Circle.coe_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, Circle.coe_exp,
    show ((c : ℝ) * (Real.pi / (c : ℝ)) : ℝ) = Real.pi by field_simp, Complex.exp_pi_mul_I]
  norm_num

private theorem torus_zpow_sep {w w₁ : ℤ × ℤ} (hne : w ≠ w₁) :
    ∃ g : CoordTorus2,
      (g.1 : ℂ) ^ w.1 * (g.2 : ℂ) ^ w.2 ≠ (g.1 : ℂ) ^ w₁.1 * (g.2 : ℂ) ^ w₁.2 := by
  by_cases h1 : w.1 = w₁.1
  · obtain ⟨v, hv⟩ := circle_zpow_ne_one_of_ne_zero (sub_ne_zero.mpr fun h ↦ hne (Prod.ext h1 h))
    refine ⟨(1, v), fun heq ↦ hv ?_⟩
    simp only [Circle.coe_one, one_zpow, one_mul] at heq
    rw [zpow_sub₀ (Circle.coe_ne_zero v), heq, div_self (zpow_ne_zero _ (Circle.coe_ne_zero v))]
  · obtain ⟨u, hu⟩ := circle_zpow_ne_one_of_ne_zero (sub_ne_zero.mpr h1)
    refine ⟨(u, 1), fun heq ↦ hu ?_⟩
    simp only [Circle.coe_one, one_zpow, mul_one] at heq
    rw [zpow_sub₀ (Circle.coe_ne_zero u), heq, div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]

private theorem torusWeightSpace_sum_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) :
    ∀ (n : ℕ) (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → E),
      s.card = n → (∀ w ∈ s, f w ∈ torusWeightSpace ρ w.1 w.2) →
      (∑ w ∈ s, f w) = 0 → ∀ w ∈ s, f w = 0 := by
  intro n; induction n with
  | zero =>
    intro s _ hcard _ _ w hw
    exact False.elim (Finset.notMem_empty _ (Finset.card_eq_zero.mp hcard ▸ hw))
  | succ n ih =>
    intro s f hcard hf hsum w hw
    by_cases he : s.erase w = ∅
    · have hs : s = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, fun z hz ↦ by
        by_contra hne; exact Finset.notMem_empty _ (he ▸ Finset.mem_erase.mpr ⟨hne, hz⟩)⟩
      rwa [hs, Finset.sum_singleton] at hsum
    · obtain ⟨w₁, hw₁⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨hne, hw₁s⟩ := Finset.mem_erase.mp hw₁
      obtain ⟨g₀, hne_c⟩ := torus_zpow_sep hne.symm
      let c₁ : ℂ := (g₀.1 : ℂ) ^ w₁.1 * (g₀.2 : ℂ) ^ w₁.2
      let L : E →ₗ[ℂ] E := ρ g₀ - c₁ • LinearMap.id
      have hLf_sum : ∑ x ∈ s.erase w₁, L (f x) = 0 := by
        have h1 : L (f w₁) = 0 := by
          simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            (mem_torusWeightSpace_iff ρ w₁.1 w₁.2 _).mp (hf w₁ hw₁s) g₀.1 g₀.2, sub_self, c₁]
        have h2 : ∑ x ∈ s, L (f x) = 0 := by rw [← map_sum, hsum, map_zero]
        rwa [← Finset.add_sum_erase s _ hw₁s, h1, zero_add] at h2
      have hLf_mem : ∀ x ∈ s.erase w₁, L (f x) ∈ torusWeightSpace ρ x.1 x.2 := fun x hx ↦ by
        have hxW := hf x (Finset.mem_erase.mp hx).2
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          (mem_torusWeightSpace_iff ρ x.1 x.2 _).mp hxW g₀.1 g₀.2, ← sub_smul]
        exact Submodule.smul_mem _ _ hxW
      have hLw := ih (s.erase w₁) (fun x ↦ L (f x))
        (by rw [Finset.card_erase_of_mem hw₁s, hcard]; simp)
        hLf_mem hLf_sum w (Finset.mem_erase.mpr ⟨hne.symm, hw⟩)
      have hLfw : L (f w) = ((g₀.1 : ℂ) ^ w.1 * (g₀.2 : ℂ) ^ w.2 - c₁) • f w := by
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          (mem_torusWeightSpace_iff ρ w.1 w.2 _).mp (hf w hw) g₀.1 g₀.2, ← sub_smul]
      rw [hLfw] at hLw
      exact (smul_eq_zero.mp hLw).resolve_left (sub_ne_zero.mpr hne_c)

/-- Weight spaces of any `CoordTorus2`-representation are independent. -/
theorem iSupIndep_torusWeightSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) :
    iSupIndep (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  exact fun s v hv hsum w hw ↦ torusWeightSpace_sum_eq_zero ρ s.card s v rfl hv hsum w hw

/-- Finiteness of the set of nonzero `T²`-weights of a finite-dimensional `T²`-representation. -/
theorem finite_torusWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ CoordTorus2 E) :
    { w : ℤ × ℤ | torusWeightSpace ρ w.1 w.2 ≠ ⊥ }.Finite := by
  classical
  by_contra hinf
  have hinf' : { w : ℤ × ℤ | torusWeightSpace ρ w.1 w.2 ≠ ⊥ }.Infinite := hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (Module.finrank ℂ E + 1)
  choose v hv_mem hv_ne using fun x : s ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hs_sub x.2)
  have hle := ((iSupIndep_torusWeightSpace ρ).comp Subtype.val_injective).linearIndependent
    (fun x : s ↦ torusWeightSpace ρ x.1.1 x.1.2) hv_mem hv_ne |>.fintype_card_le_finrank
  rw [Fintype.card_coe, hs_card] at hle; omega

/-- Finite support of `T²`-weights of a finite-dimensional `CoordTorus2`-representation. -/
def torusWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) : Finset (ℤ × ℤ) :=
  (finite_torusWeightSupport ρ).toFinset

@[simp]
theorem mem_torusWeightSupport {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) (w : ℤ × ℤ) :
    w ∈ torusWeightSupport ρ ↔ torusWeightSpace ρ w.1 w.2 ≠ ⊥ :=
  Set.Finite.mem_toFinset _

/-- Two-variable `T²`-character `∑_{(a₁,a₂)} dim(E_{a₁,a₂}) u^{a₁} v^{a₂} ∈ ℤ[u±¹, v±¹]` of a
finite-dimensional `CoordTorus2`-representation. -/
def torusBivarChar {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) : BivariateLaurent ℤ :=
  ∑ w ∈ torusWeightSupport ρ,
    (Module.finrank ℂ (torusWeightSpace ρ w.1 w.2) : ℤ) •
      LaurentPolynomial.monomial ℤ w.1 w.2

theorem torusBivarChar_def {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) :
    torusBivarChar ρ = ∑ w ∈ torusWeightSupport ρ,
      (Module.finrank ℂ (torusWeightSpace ρ w.1 w.2) : ℤ) •
        LaurentPolynomial.monomial ℤ w.1 w.2 := (rfl)

private theorem bivar_finset_sum_coeff {α : Type*} (s : Finset α)
    (f : α → BivariateLaurent ℤ) (l m : ℤ) :
    (((∑ i ∈ s, f i).coeff m).coeff l) = ∑ i ∈ s, ((f i).coeff m).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx, AddMonoidAlgebra.coeff_add, *]

private theorem zsmul_monomial_coeff_coeff (c l m j k : ℤ) :
    (((c • LaurentPolynomial.monomial ℤ l m).coeff k).coeff j) =
      if k = m ∧ j = l then c else 0 := by
  rw [zsmul_eq_mul, show (c : BivariateLaurent ℤ) = LaurentPolynomial.C (LaurentPolynomial.C c)
      by simp [map_intCast],
    LaurentPolynomial.coeff_coeff_C_C_mul_monomial]
  by_cases hm : m = k
  · subst hm; by_cases hl : l = j <;> simp [hl, Ne.symm]
  · simp [hm, Ne.symm hm]

@[simp]
theorem torusBivarChar_coeff {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ CoordTorus2 E) (a₁ a₂ : ℤ) :
    (((torusBivarChar ρ).coeff a₂).coeff a₁) =
      (Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) : ℤ) := by
  classical
  rw [torusBivarChar_def, bivar_finset_sum_coeff]
  simp_rw [zsmul_monomial_coeff_coeff]
  by_cases hw : (a₁, a₂) ∈ torusWeightSupport ρ
  · rw [Finset.sum_eq_single (a₁, a₂)]
    · simp
    · intro b _ hne
      simp [show ¬(a₂ = b.2 ∧ a₁ = b.1) from fun h ↦ hne (Prod.ext h.2.symm h.1.symm)]
    · intro hna; exact absurd hw hna
  · have hbot : torusWeightSpace ρ a₁ a₂ = ⊥ := by simpa [mem_torusWeightSupport] using hw
    rw [Finset.sum_eq_zero, hbot, finrank_bot, Nat.cast_zero]
    intro b hb
    have hne : (a₁, a₂) ≠ b := fun h ↦ hw (h ▸ hb)
    simp [show ¬(a₂ = b.2 ∧ a₁ = b.1) from fun h ↦ hne (Prod.ext h.2 h.1)]

private theorem parityNeg_eq_signParity (a : ℤ × ℤ) : parityNeg a.1 a.2 = signParity a := by
  rw [parityNeg_apply, signParity_def]

private theorem natAbs_add_div_two_eq_spinOneNorm (a : ℤ × ℤ) :
    (|a.1| + |a.2|).natAbs / 2 = spinOneNorm a := by
  rw [spinOneNorm_def, Int.abs_eq_natAbs a.1, Int.abs_eq_natAbs a.2, ← Int.natCast_add,
    Int.natAbs_natCast]

private theorem finrank_lens_weight_core
    (H : Submodule ℂ PolySpinor) (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ)
    (k : ℕ) (δ : ℕ) (a₁ a₂ : ℤ) (S : ℕ → Finset (ℤ × ℤ))
    (hH : Module.finrank ℂ ↥(H ⊓ spinTorusWeightSpace a₁ a₂) =
      if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((k : ℤ) + 1) ∧
          parityNeg a₁ a₂ % 2 = (k + 1 - (|a₁| + |a₂|).natAbs / 2 + δ) % 2 then 1 else 0)
    (hS : ∀ r, (a₁, a₂) ∈ S r ↔
      Odd a₁ ∧ Odd a₂ ∧ (a₁ : ZMod p) + (q : ZMod p) * (a₂ : ZMod p) = 0 ∧
        spinOneNorm (a₁, a₂) = k + 1 - r ∧ signParity (a₁, a₂) % 2 = (r + δ) % 2)
    (ρ : Representation ℂ CoordTorus2 ↥(H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)))
    (hρ : ∀ g x, ((ρ g x : ↥(H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id))) :
        PolySpinor) = spinTorusPolyAct g.1 g.2 x.1) :
    Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) =
      if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then 1 else 0 := by
  classical
  let E := H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)
  let W := spinTorusWeightSpace a₁ a₂
  have heq_sub : torusWeightSpace ρ a₁ a₂ = W.comap E.subtype := by
    ext x; rw [mem_torusWeightSpace_iff, Submodule.mem_comap, mem_spinTorusWeightSpace_iff]
    exact ⟨fun h u v' ↦ by simpa [hρ] using congrArg Subtype.val (h u v'),
      fun h u v' ↦ Subtype.ext (by rw [hρ]; exact h u v')⟩
  let e : ↥(W.comap E.subtype) ≃ₗ[ℂ] ↥(E ⊓ W) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq_sub, e.finrank_eq]
  by_cases hcong : (a₁ : ZMod p) + (q : ZMod p) * (a₂ : ZMod p) = 0
  · have hω := (oddSpinDeckGen_weight_eq_one_iff hp q a₁ a₂).mpr hcong
    have hinf : E ⊓ W = H ⊓ W := by
      ext x
      simp only [E, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, sub_eq_zero]
      refine ⟨fun ⟨⟨hxH, _⟩, hxW⟩ ↦ ⟨hxH, hxW⟩, fun ⟨hxH, hxW⟩ ↦ ⟨⟨hxH, ?_⟩, hxW⟩⟩
      rw [lensSpinDeckOp_apply, (mem_spinTorusWeightSpace_iff.mp hxW) _ _, hω, one_smul]
    rw [hinf, hH]
    by_cases hcond : Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((k : ℤ) + 1) ∧
        parityNeg a₁ a₂ % 2 = (k + 1 - (|a₁| + |a₂|).natAbs / 2 + δ) % 2
    · have hex : (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S := by
        rw [Finset.mem_biUnion]
        have h2n := two_mul_spinOneNorm (a := (a₁, a₂)) hcond.1 hcond.2.1
        have hpos := spinOneNorm_pos (a := (a₁, a₂)) hcond.1 hcond.2.1
        have hdiv := natAbs_add_div_two_eq_spinOneNorm (a₁, a₂)
        have hle : (a₁.natAbs : ℤ) + a₂.natAbs ≤ 2 * ((k : ℤ) + 1) := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs]; exact hcond.2.2.1
        refine ⟨k + 1 - spinOneNorm (a₁, a₂), Finset.mem_range.mpr (by omega), (hS _).mpr ?_⟩
        refine ⟨hcond.1, hcond.2.1, hcong, by omega, ?_⟩
        rw [← parityNeg_eq_signParity (a₁, a₂), hcond.2.2.2, hdiv]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
    · have hno : (a₁, a₂) ∉ (Finset.range (k + 1)).biUnion S := fun hmem ↦ by
        rcases Finset.mem_biUnion.mp hmem with ⟨r, hr, ha⟩
        have ha' := (hS r).mp ha; rw [Finset.mem_range] at hr
        apply hcond
        have h2n := two_mul_spinOneNorm (a := (a₁, a₂)) ha'.1 ha'.2.1
        have hdiv := natAbs_add_div_two_eq_spinOneNorm (a₁, a₂)
        refine ⟨ha'.1, ha'.2.1, ?_, ?_⟩
        · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
          exact Int.ofNat_le.mpr (show a₁.natAbs + a₂.natAbs ≤ 2 * (k + 1) by omega)
        · rw [parityNeg_eq_signParity (a₁, a₂), ha'.2.2.2.2, hdiv, ha'.2.2.2.1]; congr 1; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
  · have hω : (oddSpinDeckGen p : ℂ) ^ a₁ *
        ((oddSpinDeckGen p ^ q.val.val : Circle) : ℂ) ^ a₂ ≠ 1 := fun h1 ↦
      hcong ((oddSpinDeckGen_weight_eq_one_iff hp q a₁ a₂).mp h1)
    have hbot : E ⊓ W = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxE, hxW⟩; rw [Submodule.mem_bot]
      have hxdeck : lensSpinDeckOp p q x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hxE.2)
      have hxact := (mem_spinTorusWeightSpace_iff.mp hxW)
        (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val)
      rw [← lensSpinDeckOp_apply, hxdeck] at hxact
      have hsub : ((oddSpinDeckGen p : ℂ) ^ a₁ *
          ((oddSpinDeckGen p ^ q.val.val : Circle) : ℂ) ^ a₂ - 1) • x = 0 := by
        rw [sub_smul, one_smul, ← hxact, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω)
    have hno : (a₁, a₂) ∉ (Finset.range (k + 1)).biUnion S := fun hmem ↦
      let ⟨r, _, ha⟩ := Finset.mem_biUnion.mp hmem; hcong ((hS r).mp ha).2.2.1
    rw [hbot, finrank_bot, ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]

private theorem isInternal_torusWeightSpace_of_le_harmonic (H : Submodule ℂ PolySpinor)
    (hH : DirectSum.IsInternal (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap H.subtype))
    (p : ℕ) (q : (ZMod p)ˣ) (hcomm : ∀ u v x, x ∈ H → spinTorusPolyAct u v x ∈ H) :
    let E := H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap E.subtype) := by
  intro E
  have hind : iSupIndep (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap E.subtype) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum w hw
    have hH0 : ∑ x ∈ s, (⟨(v x).1, (v x).2.1⟩ : H) = 0 := by
      ext1; simpa using congrArg Subtype.val hsum
    have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      hH.submodule_iSupIndep s (fun x ↦ ⟨(v x).1, (v x).2.1⟩)
      (fun x hx ↦ hv x hx) hH0 w hw
    exact Subtype.ext (congrArg (fun z : H ↦ (z : PolySpinor)) hzero)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind (eq_top_iff.mpr ?_)
  rintro ⟨x, hxE⟩ _
  have hxH : (⟨x, hxE.1⟩ : H) ∈ ⨆ w : ℤ × ℤ, (spinTorusWeightSpace w.1 w.2).comap H.subtype := by
    rw [hH.submodule_iSup_eq_top]; trivial
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hxH
  obtain ⟨g, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hF
  let L : PolySpinor →ₗ[ℂ] PolySpinor := lensSpinDeckOp p q - LinearMap.id
  have hL_in_H : ∀ y ∈ H, L y ∈ H := fun y hy ↦ by
    refine Submodule.sub_mem _ ?_ hy
    rw [lensSpinDeckOp_apply]
    exact hcomm _ _ y hy
  have hLg_mem : ∀ w ∈ F, (⟨L (g w).1.1, hL_in_H _ (g w).1.2⟩ : H) ∈
      (spinTorusWeightSpace w.1 w.2).comap H.subtype := fun w _ ↦ by
    have hgW : (g w).1.1 ∈ spinTorusWeightSpace w.1 w.2 := (g w).2
    let ω : ℂ := (oddSpinDeckGen p : ℂ) ^ w.1 *
      ((oddSpinDeckGen p ^ q.val.val : Circle) : ℂ) ^ w.2
    have hLval : L (g w).1.1 = (ω - 1) • (g w).1.1 := by
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, lensSpinDeckOp_apply, sub_smul,
        one_smul, ω]
      rw [(mem_spinTorusWeightSpace_iff.mp hgW) (oddSpinDeckGen p) (oddSpinDeckGen p ^ q.val.val)]
    change L (g w).1.1 ∈ spinTorusWeightSpace w.1 w.2
    rw [hLval]; exact Submodule.smul_mem _ _ hgW
  have hLg_sum : ∑ w ∈ F, (⟨L (g w).1.1, hL_in_H _ (g w).1.2⟩ : H) = 0 := by
    ext1; simp only [Submodule.coe_sum]
    have hsumP : ∑ w ∈ F, (g w).1.1 = x := by simpa using congrArg Subtype.val hsum
    rw [← map_sum, hsumP]; exact LinearMap.mem_ker.mp hxE.2
  have hLg0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    hH.submodule_iSupIndep F (fun w ↦ ⟨L (g w).1.1, hL_in_H _ (g w).1.2⟩) hLg_mem hLg_sum
  have hgE : ∀ w ∈ F, (g w).1.1 ∈ E := fun w hw ↦
    ⟨(g w).1.2, LinearMap.mem_ker.mpr (congrArg Subtype.val (hLg0 w hw))⟩
  have hxEq : (⟨x, hxE⟩ : E) = ∑ w ∈ F.attach, ⟨(g w.1).1.1, hgE w.1 w.2⟩ := by
    ext1; simp only [Submodule.coe_sum]
    rw [Finset.sum_attach F (fun w ↦ (g w).1.1)]
    simpa using (congrArg Subtype.val hsum).symm
  rw [hxEq]; exact Submodule.sum_mem _ fun w _ ↦ Submodule.mem_iSup_of_mem w.1 (g w.1).2

private theorem spinWeightSpace_eq_iSup_torus {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E)
    (hdec : DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2)) (a₁ : ℤ) :
    spinWeightSpace (ρ.comp spin2ToTorus) a₁ = ⨆ a₂ : ℤ, torusWeightSpace ρ a₁ a₂ := by
  refine le_antisymm ?_ (iSup_le fun a₂ x hx ↦ (mem_spinWeightSpace_iff _ _ _).mpr fun g ↦ ?_)
  · intro x hx
    have hxtop : x ∈ ⨆ w : ℤ × ℤ, torusWeightSpace ρ w.1 w.2 := by
      rw [hdec.submodule_iSup_eq_top]; trivial
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hxtop
    obtain ⟨g, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hF
    have hg_zero : ∀ w ∈ F, w.1 ≠ a₁ → (g w : E) = 0 := fun w hw hne ↦ by
      obtain ⟨u, hu⟩ := circle_zpow_ne_one_of_ne_zero (sub_ne_zero.mpr hne)
      have hdiff_ne : (u : ℂ) ^ w.1 - (u : ℂ) ^ a₁ ≠ 0 := fun heq ↦ hu <| by
        rw [zpow_sub₀ (Circle.coe_ne_zero u), sub_eq_zero.mp heq,
          div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]
      let L : E →ₗ[ℂ] E := ρ (u, 1) - (u : ℂ) ^ a₁ • LinearMap.id
      have hLmem : ∀ w' ∈ F, L (g w').1 ∈ torusWeightSpace ρ w'.1 w'.2 := fun w' _ ↦ by
        have hact := (mem_torusWeightSpace_iff ρ w'.1 w'.2 (g w').1).mp (g w').2 u 1
        simp only [Circle.coe_one, one_zpow, mul_one] at hact
        change ρ (u, 1) (g w').1 - (u : ℂ) ^ a₁ • (g w').1 ∈ torusWeightSpace ρ w'.1 w'.2
        rw [hact, ← sub_smul]; exact Submodule.smul_mem _ _ (g w').2
      have hLsum : ∑ w' ∈ F, L (g w').1 = 0 := by
        rw [← map_sum, hsum]
        have hxact := (mem_spinWeightSpace_iff (ρ.comp spin2ToTorus) a₁ x).mp hx
          (spin2EquivCircle.symm u)
        change ρ (spin2ToTorus (spin2EquivCircle.symm u)) x =
          (spin2FundChar (spin2EquivCircle.symm u) : ℂ) ^ a₁ • x at hxact
        rw [spin2ToTorus_apply, spin2FundChar_symm] at hxact; simp [L, hxact]
      have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        hdec.submodule_iSupIndep F (fun w' ↦ L (g w').1) hLmem hLsum w hw
      have hLw : L (g w).1 = ((u : ℂ) ^ w.1 - (u : ℂ) ^ a₁) • (g w).1 := by
        have hact := (mem_torusWeightSpace_iff ρ w.1 w.2 (g w).1).mp (g w).2 u 1
        simp only [Circle.coe_one, one_zpow, mul_one] at hact
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hact,
          ← sub_smul]
      rw [hLw] at h0; exact (smul_eq_zero.mp h0).resolve_left hdiff_ne
    rw [← hsum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    by_cases h1 : w.1 = a₁
    · exact Submodule.mem_iSup_of_mem w.2 (h1 ▸ (g w).2)
    · rw [hg_zero w hw h1]; exact zero_mem _
  · simpa [spin2ToTorus_apply] using
      (mem_torusWeightSpace_iff ρ a₁ a₂ x).mp hx (spin2FundChar g) 1

private theorem card_biUnion_filter_shells (k : ℕ) (a₁ : ℤ) (S : ℕ → Finset (ℤ × ℤ))
    (hnorm : ∀ r ∈ Finset.range (k + 1), ∀ a ∈ S r, spinOneNorm a = k + 1 - r) :
    let B : Finset ℤ := Finset.Icc (-(2 * (k : ℤ) + 3)) (2 * (k : ℤ) + 3)
    (∑ a₂ ∈ B, (if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then (1 : ℕ) else 0)) =
      ∑ r ∈ Finset.range (k + 1), ((S r).filter fun a ↦ a.1 = a₁).card := by
  intro B
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (k + 1))
      (fun r ↦ (S r).filter fun a ↦ a.1 = a₁) := by
    intro r₁ hr₁ r₂ hr₂ hne; rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have hn₁ := hnorm r₁ hr₁ a (Finset.mem_filter.mp ha₁).1
    have hn₂ := hnorm r₂ hr₂ a (Finset.mem_filter.mp ha₂).1
    have hr₁' := Finset.mem_range.mp hr₁; have hr₂' := Finset.mem_range.mp hr₂
    exact hne (by omega)
  rw [← Finset.sum_filter (p := fun a₂ ↦ (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S)]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_bij (fun a₂ _ ↦ (a₁, a₂)) ?_ ?_ ?_
  · intro a₂ ha₂
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp ha₂).2 with ⟨r, hr, ha⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  · intro _ _ _ _ hab; exact (Prod.ext_iff.mp hab).2
  · intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨r, hr, ha⟩
    obtain ⟨haS, ha1⟩ := Finset.mem_filter.mp ha
    have hn := hnorm r hr a haS; have hr' := Finset.mem_range.mp hr
    have hnat : a.1.natAbs + a.2.natAbs ≤ 2 * (k + 1) + 1 := by
      have : spinOneNorm a ≤ k + 1 := by omega
      rw [spinOneNorm_def] at this; omega
    rcases a with ⟨x, y⟩; dsimp only at ha1 hnat; subst ha1
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_biUnion.mpr ⟨r, hr, haS⟩⟩, rfl⟩

private theorem finrank_spinWeight_of_torus_shells {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ CoordTorus2 E)
    (hdec : DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2))
    (k : ℕ) (S : ℕ → Finset (ℤ × ℤ))
    (hfin : ∀ a₁ a₂ : ℤ, Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) =
      if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then 1 else 0)
    (hodd : ∀ r ∈ Finset.range (k + 1), ∀ a ∈ S r, Odd a.1 ∧ Odd a.2)
    (hnorm : ∀ r ∈ Finset.range (k + 1), ∀ a ∈ S r, spinOneNorm a = k + 1 - r) (a₁ : ℤ) :
    Module.finrank ℂ (spinWeightSpace (ρ.comp spin2ToTorus) a₁) =
      ∑ r ∈ Finset.range (k + 1), ((S r).filter fun a ↦ a.1 = a₁).card := by
  let B : Finset ℤ := Finset.Icc (-(2 * (k : ℤ) + 3)) (2 * (k : ℤ) + 3)
  have hsp : spinWeightSpace (ρ.comp spin2ToTorus) a₁ =
      ⨆ a₂ : ↥B, torusWeightSpace ρ a₁ a₂.1 := by
    rw [spinWeightSpace_eq_iSup_torus ρ hdec]
    refine le_antisymm (iSup_le fun a₂ ↦ ?_) (iSup_le fun a₂ ↦ le_iSup _ a₂.1)
    by_cases ha₂ : a₂ ∈ B
    · exact le_iSup (fun b : ↥B ↦ torusWeightSpace ρ a₁ b.1) ⟨a₂, ha₂⟩
    · have h0 : Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) = 0 := by
        rw [hfin a₁ a₂]
        have hno : (a₁, a₂) ∉ (Finset.range (k + 1)).biUnion S := fun hmem ↦ by
          rcases Finset.mem_biUnion.mp hmem with ⟨r, hr, ha⟩
          have ho := hodd r hr (a₁, a₂) ha
          have h2n := two_mul_spinOneNorm (a := (a₁, a₂)) ho.1 ho.2
          have hn := hnorm r hr (a₁, a₂) ha; have hr' := Finset.mem_range.mp hr
          exact ha₂ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
      rw [Submodule.finrank_eq_zero.mp h0]; exact bot_le
  have hindB : iSupIndep (fun a₂ : ↥B ↦ torusWeightSpace ρ a₁ a₂.1) :=
    (iSupIndep_torusWeightSpace ρ).comp (f := fun b : ↥B ↦ (a₁, b.1))
      (fun _ _ hxy ↦ Subtype.ext (Prod.ext_iff.mp hxy).2)
  rw [hsp, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindB,
    Finset.sum_coe_sort B (fun a₂ ↦ Module.finrank ℂ (torusWeightSpace ρ a₁ a₂))]
  simp_rw [hfin a₁]; exact card_biUnion_filter_shells k a₁ S hnorm

private theorem isInternal_torusWeightSpace_transport {E : Submodule ℂ PolySpinor}
    (hE : DirectSum.IsInternal (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap E.subtype))
    (ρ : Representation ℂ CoordTorus2 E)
    (hρ : ∀ g x, ((ρ g x : E) : PolySpinor) = spinTorusPolyAct g.1 g.2 x.1) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2) := by
  have heq : (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2) =
      fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap E.subtype := by
    ext w x; rw [mem_torusWeightSpace_iff, Submodule.mem_comap, mem_spinTorusWeightSpace_iff]
    exact ⟨fun h u v' ↦ by simpa [hρ] using congrArg Subtype.val (h u v'),
      fun h u v' ↦ Subtype.ext (by rw [hρ]; exact h u v')⟩
  rwa [heq]

private theorem diracEigenspace_weight_core
    (H : Submodule ℂ PolySpinor) [FiniteDimensional ℂ H]
    (hH_int : DirectSum.IsInternal
      (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap H.subtype))
    (hH_comm : ∀ u v : Circle, ∀ x ∈ H, spinTorusPolyAct u v x ∈ H)
    (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ) (k δ : ℕ) (S : ℕ → Finset (ℤ × ℤ))
    (hH_fin : ∀ a₁ a₂ : ℤ, Module.finrank ℂ ↥(H ⊓ spinTorusWeightSpace a₁ a₂) =
      if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((k : ℤ) + 1) ∧
          parityNeg a₁ a₂ % 2 = (k + 1 - (|a₁| + |a₂|).natAbs / 2 + δ) % 2 then 1 else 0)
    (hS : ∀ r a, a ∈ S r ↔
      Odd a.1 ∧ Odd a.2 ∧ (a.1 : ZMod p) + (q : ZMod p) * (a.2 : ZMod p) = 0 ∧
        spinOneNorm a = k + 1 - r ∧ signParity a % 2 = (r + δ) % 2)
    (E : Submodule ℂ PolySpinor)
    (hE : E = H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id))
    (ρ : Representation ℂ CoordTorus2 E)
    (hρ : ∀ g x, ((ρ g x : E) : PolySpinor) = spinTorusPolyAct g.1 g.2 x.1) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2) ∧
      (∀ a₁ a₂ : ℤ, Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) =
        if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then 1 else 0) ∧
      (∀ a₁ a₂ : ℤ, Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) = 1 ↔
        ∃ r ∈ Finset.range (k + 1), (a₁, a₂) ∈ S r) ∧
      (∀ a₁ : ℤ, Module.finrank ℂ (spinWeightSpace (ρ.comp spin2ToTorus) a₁) =
        ∑ r ∈ Finset.range (k + 1), ((S r).filter fun a ↦ a.1 = a₁).card) := by
  subst hE
  have : FiniteDimensional ℂ ↥(H ⊓ LinearMap.ker (lensSpinDeckOp p q - LinearMap.id)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hdec := isInternal_torusWeightSpace_transport
    (isInternal_torusWeightSpace_of_le_harmonic H hH_int p q hH_comm) ρ hρ
  have hfin : ∀ a₁ a₂ : ℤ, Module.finrank ℂ (torusWeightSpace ρ a₁ a₂) =
      if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then 1 else 0 :=
    fun a₁ a₂ ↦ finrank_lens_weight_core H p hp q k δ a₁ a₂ S (hH_fin a₁ a₂)
      (fun r ↦ hS r (a₁, a₂)) ρ hρ
  refine ⟨hdec, hfin, fun a₁ a₂ ↦ ?_, ?_⟩
  · rw [hfin a₁ a₂, ← Finset.mem_biUnion]; split_ifs with h <;> simp [h]
  · exact finrank_spinWeight_of_torus_shells ρ hdec k S hfin
      (fun r _ a ha ↦ ⟨((hS r a).mp ha).1, ((hS r a).mp ha).2.1⟩)
      (fun r _ a ha ↦ ((hS r a).mp ha).2.2.2.1)

/-- **Dirac positive eigenspace weight decomposition (`§2.2`).**
For odd `p`, `q ∈ (ℤ/pℤ)ˣ`, and `k : ℕ`:
1. `DiracEigenspacePlus p q k` decomposes internally over `T²`-weight spaces;
2. each `(a₁, a₂)` weight space has `ℂ`-dimension `1` iff `(a₁, a₂) ∈ posParityShell p q k r`
   for some `0 ≤ r ≤ k` (and `0` otherwise);
3. each `a₁` `Spin(2)`-weight space has dimension equal to the `a₁`-slice cardinality of
   `⋃_{r=0}^k ℒ_{k,r}^+(p, q)`. -/
theorem diracEigenspacePlus_weight_decomposition (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ) (k : ℕ) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace (diracTorusRepPlus p q k) w.1 w.2) ∧
      (∀ a₁ a₂ : ℤ,
        Module.finrank ℂ (torusWeightSpace (diracTorusRepPlus p q k) a₁ a₂) =
          if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion (posParityShell p q k) then 1 else 0) ∧
      (∀ a₁ a₂ : ℤ,
        Module.finrank ℂ (torusWeightSpace (diracTorusRepPlus p q k) a₁ a₂) = 1 ↔
          ∃ r ∈ Finset.range (k + 1), (a₁, a₂) ∈ posParityShell p q k r) ∧
      (∀ a₁ : ℤ,
        Module.finrank ℂ (spinWeightSpace (diracSpin2RepPlus p q k) a₁) =
          ∑ r ∈ Finset.range (k + 1),
            ((posParityShell p q k r).filter fun a ↦ a.1 = a₁).card) := by
  rw [diracSpin2RepPlus_def]
  exact diracEigenspace_weight_core (HarmonicDiracPlus k)
    (isInternal_harmonicDiracPlus_weightSpace k)
    (fun u v _ hx ↦ spinTorusPolyAct_mem_harmonicDiracPlus u v hx) p hp q k 1
    (posParityShell p q k) (finrank_harmonicDiracPlus_weightSpace k) (mem_posParityShell p q k)
    (DiracHarmonicEigenspacePlus p q k) (DiracHarmonicEigenspacePlus_def p q k)
    (diracTorusRepPlus p q k) (diracTorusRepPlus_apply p q k)

/-- **Dirac negative eigenspace weight decomposition (`§2.2`).**
Analogous internal `T²` decomposition and `negParityShell` multiplicity match for
`DiracEigenspaceMinus p q k`. -/
theorem diracEigenspaceMinus_weight_decomposition (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ) (k : ℕ) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace (diracTorusRepMinus p q k) w.1 w.2) ∧
      (∀ a₁ a₂ : ℤ,
        Module.finrank ℂ (torusWeightSpace (diracTorusRepMinus p q k) a₁ a₂) =
          if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion (negParityShell p q k) then 1 else 0) ∧
      (∀ a₁ a₂ : ℤ,
        Module.finrank ℂ (torusWeightSpace (diracTorusRepMinus p q k) a₁ a₂) = 1 ↔
          ∃ r ∈ Finset.range (k + 1), (a₁, a₂) ∈ negParityShell p q k r) ∧
      (∀ a₁ : ℤ,
        Module.finrank ℂ (spinWeightSpace (diracSpin2RepMinus p q k) a₁) =
          ∑ r ∈ Finset.range (k + 1),
            ((negParityShell p q k r).filter fun a ↦ a.1 = a₁).card) := by
  rw [diracSpin2RepMinus_def]
  exact diracEigenspace_weight_core (HarmonicDiracMinus k)
    (isInternal_harmonicDiracMinus_weightSpace k)
    (fun u v _ hx ↦ spinTorusPolyAct_mem_harmonicDiracMinus u v hx) p hp q k 0
    (negParityShell p q k) (finrank_harmonicDiracMinus_weightSpace k) (mem_negParityShell p q k)
    (DiracHarmonicEigenspaceMinus p q k) (DiracHarmonicEigenspaceMinus_def p q k)
    (diracTorusRepMinus p q k) (diracTorusRepMinus_apply p q k)

/-! ### 4. Main theorems: Spin-Fourier character formula (`§2.2–2.3`) & `L(25, 4)` (`§6.1`) -/

private theorem spinWeightSpace_isInternal_support {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ Spin2 E)
    (hdec : DirectSum.IsInternal (fun n : ℤ ↦ spinWeightSpace ρ n)) :
    DirectSum.IsInternal (fun n : spinWeightSupport ρ ↦ spinWeightSpace ρ n.1) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hdec.submodule_iSupIndep.comp Subtype.val_injective) (le_antisymm le_top ?_)
  rw [← hdec.submodule_iSup_eq_top]
  refine iSup_le fun n ↦ ?_
  by_cases hn : n ∈ spinWeightSupport ρ
  · exact le_iSup (fun m : spinWeightSupport ρ ↦ spinWeightSpace ρ m.1) ⟨n, hn⟩
  · rw [show spinWeightSpace ρ n = ⊥ by simpa [mem_spinWeightSupport] using hn]; exact bot_le

private theorem spinWeightSpace_isInternal_of_torus {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ CoordTorus2 E)
    (hdec : DirectSum.IsInternal (fun w : ℤ × ℤ ↦ torusWeightSpace ρ w.1 w.2)) :
    DirectSum.IsInternal (fun a₁ : ℤ ↦ spinWeightSpace (ρ.comp spin2ToTorus) a₁) := by
  have hind : iSupIndep (fun a₁ : ℤ ↦ spinWeightSpace (ρ.comp spin2ToTorus) a₁) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum a₁ ha₁
    have hv_sum : ∀ i ∈ s, ∃ (F : Finset ℤ) (g : ℤ → E),
        (∀ a₂ ∈ F, g a₂ ∈ torusWeightSpace ρ i a₂) ∧ ∑ a₂ ∈ F, g a₂ = v i := fun i hi ↦ by
      have hi' : v i ∈ ⨆ a₂ : ℤ, torusWeightSpace ρ i a₂ := by
        rw [← spinWeightSpace_eq_iSup_torus ρ hdec i]; exact hv i hi
      obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp hi'
      obtain ⟨g, hg⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hF
      exact ⟨F, fun a₂ ↦ (g a₂).1, fun a₂ _ ↦ (g a₂).2, hg⟩
    choose F g hg_mem hg_sum using hv_sum
    let U : Finset (ℤ × ℤ) := s.attach.biUnion fun i ↦ (F i.1 i.2).image fun a₂ ↦ (i.1, a₂)
    let f : ℤ × ℤ → E := fun w ↦ if h : w.1 ∈ s then g w.1 h w.2 else 0
    have hf_mem : ∀ w ∈ U, f w ∈ torusWeightSpace ρ w.1 w.2 := fun w hw ↦ by
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨a₂, ha₂, rfl⟩
      simpa [f, i.2] using hg_mem i.1 i.2 a₂ ha₂
    have hdisj : Set.PairwiseDisjoint ↑s.attach
        (fun i : s ↦ (F i.1 i.2).image fun a₂ ↦ (i.1, a₂)) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro w hwi hwj
      rcases Finset.mem_image.mp hwi with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨b, _, hwb⟩
      exact hij (Subtype.ext (Prod.ext_iff.mp hwb).1.symm)
    have hf_sum : ∑ w ∈ U, f w = 0 := by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i ∈ s.attach, ∑ w ∈ (F i.1 i.2).image (fun a₂ ↦ (i.1, a₂)), f w
          = ∑ i ∈ s.attach, ∑ a₂ ∈ F i.1 i.2, g i.1 i.2 a₂ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_image (by intro a _ b _ hab; exact (Prod.ext_iff.mp hab).2)]
            exact Finset.sum_congr rfl fun a₂ _ ↦ by simp [f, i.2]
        _ = ∑ i ∈ s.attach, v i.1 := Finset.sum_congr rfl fun i _ ↦ hg_sum i.1 i.2
        _ = ∑ i ∈ s, v i := Finset.sum_attach s v
        _ = 0 := hsum
    have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      hdec.submodule_iSupIndep U f hf_mem hf_sum
    rw [← hg_sum a₁ ha₁]
    refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
    simpa [f, ha₁] using h0 (a₁, a₂) (Finset.mem_biUnion.mpr
      ⟨⟨a₁, ha₁⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨a₂, ha₂, rfl⟩⟩)
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind (le_antisymm le_top ?_)
  rw [← hdec.submodule_iSup_eq_top]
  exact iSup_le fun w ↦ le_trans
    (by rw [spinWeightSpace_eq_iSup_torus ρ hdec w.1]; exact le_iSup _ w.2)
    (le_iSup (fun a₁ : ℤ ↦ spinWeightSpace (ρ.comp spin2ToTorus) a₁) w.1)

private theorem spinFourierChar_eq_of_equiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [FiniteDimensional ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [FiniteDimensional ℂ E₂]
    (ρ₁ : Representation ℂ Spin2 E₁) (ρ₂ : Representation ℂ Spin2 E₂)
    (e : E₁ ≃ₗ[ℂ] E₂) (hint : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x)) :
    spinFourierChar ρ₁ = spinFourierChar ρ₂ := by
  refine LaurentPolynomial.ext fun n ↦ ?_
  rw [spinFourierChar_coeff, spinFourierChar_coeff]
  have hint' : ∀ g x, e.toLinearMap (ρ₁ g x) = ρ₂ g (e.toLinearMap x) := hint
  have heq : Submodule.map e.toLinearMap (spinWeightSpace ρ₁ n) = spinWeightSpace ρ₂ n := by
    ext y; rw [Submodule.mem_map]; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_spinWeightSpace_iff] at hx ⊢
      intro g; rw [← hint', hx g, map_smul]
    · intro hy
      refine ⟨e.symm y, (mem_spinWeightSpace_iff ρ₁ n (e.symm y)).mpr fun g ↦ ?_,
        e.apply_symm_apply y⟩
      apply e.injective
      rw [hint, e.apply_symm_apply, (mem_spinWeightSpace_iff ρ₂ n y).mp hy g, map_smul,
        e.apply_symm_apply]
  have hfin :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (spinWeightSpace ρ₁ n)).finrank_eq
  rw [heq] at hfin; exact congrArg Nat.cast hfin

private theorem rspin_finset_sum_coeff {α : Type*} (s : Finset α) (f : α → RSpin) (n : ℤ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx, AddMonoidAlgebra.coeff_add, *]

private theorem shell_coeff_eq_card_filter (S : ℕ → Finset (ℤ × ℤ)) (k : ℕ) (n : ℤ) :
    ((∑ r ∈ Finset.range (k + 1), ∑ a ∈ S r, (LaurentPolynomial.T a.1 : RSpin)).coeff n) =
      ((∑ r ∈ Finset.range (k + 1), ((S r).filter fun a ↦ a.1 = n).card : ℕ) : ℤ) := by
  classical
  rw [rspin_finset_sum_coeff]; push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rspin_finset_sum_coeff]; simp_rw [LaurentPolynomial.T_apply, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.1 = n <;> simp [ha]

private theorem bivarShell_coeff_coeff (S : ℕ → Finset (ℤ × ℤ)) (k : ℕ)
    (hnorm : ∀ r ∈ Finset.range (k + 1), ∀ a ∈ S r, spinOneNorm a = k + 1 - r) (a₁ a₂ : ℤ) :
    (((∑ r ∈ Finset.range (k + 1),
        ∑ a ∈ S r, LaurentPolynomial.monomial ℤ a.1 a.2).coeff a₂).coeff a₁) =
      if (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S then (1 : ℤ) else 0 := by
  classical
  rw [bivar_finset_sum_coeff]
  simp_rw [bivar_finset_sum_coeff, LaurentPolynomial.coeff_coeff_monomial]
  by_cases hmem : (a₁, a₂) ∈ (Finset.range (k + 1)).biUnion S
  · rcases Finset.mem_biUnion.mp hmem with ⟨r₀, hr₀, ha₀⟩
    have hr₀' := Finset.mem_range.mp hr₀; have hn₀ := hnorm r₀ hr₀ (a₁, a₂) ha₀
    rw [Finset.sum_eq_single r₀]
    · rw [Finset.sum_eq_single (a₁, a₂)]
      · simp [hmem]
      · intro b _ hne
        simp [show ¬(b.2 = a₂ ∧ b.1 = a₁) from fun h ↦ hne (Prod.ext h.2 h.1)]
      · intro hna; exact absurd ha₀ hna
    · intro r hr hne
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      by_cases heq : b.2 = a₂ ∧ b.1 = a₁
      · have hbeq : b = (a₁, a₂) := Prod.ext heq.2 heq.1; subst hbeq
        have hn := hnorm r hr (a₁, a₂) hb; have hr' := Finset.mem_range.mp hr; omega
      · simp [heq]
    · intro hna; exact absurd hr₀ hna
  · rw [Finset.sum_eq_zero]
    · simp [hmem]
    · intro r hr; refine Finset.sum_eq_zero fun b hb ↦ ?_
      by_cases heq : b.2 = a₂ ∧ b.1 = a₁
      · have hbeq : b = (a₁, a₂) := Prod.ext heq.2 heq.1; subst hbeq
        exact False.elim (hmem (Finset.mem_biUnion.mpr ⟨r, hr, hb⟩))
      · simp [heq]

/-- **Main Spin-Fourier Character Formula (`§2.2–2.3`, `OP1_submit_cleaned.tex:249`).**
For every odd `p`, unit `q ∈ (ℤ/pℤ)ˣ`, and Dirac level `k ≥ 0`:
1. Both `diracSpin2RepPlus p q k` and `diracSpin2RepMinus p q k` have odd spin weights and
   internal direct-sum decompositions over `spinWeightSupport`;
2. Their `Spin(2)`-Fourier characters equal `shellCharPos p q k` and `shellCharNeg p q k`;
3. Their difference equals `shellCharDiff p q k ∈ RSpinInvariant`, with reduced class
   `shellRedDiff p q k ∈ R̃_spin`;
4. Their bivariate `T²`-characters equal `bivarShellCharPos p q k` and `bivarShellCharNeg p q k`,
   with difference `bivarShellCharDiff p q k`;
5. The continuous spherical Dirac eigenspaces `DiracSphereEigenspacePlus`/`Minus` on `S³`
   realize the exact same `Spin(2)`-Fourier characters. -/
theorem spin_fourier_character_formula (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ) (k : ℕ) :
    HasOddSpinWeights (diracSpin2RepPlus p q k) ∧
      HasOddSpinWeights (diracSpin2RepMinus p q k) ∧
      DirectSum.IsInternal (fun n : spinWeightSupport (diracSpin2RepPlus p q k) ↦
        spinWeightSpace (diracSpin2RepPlus p q k) n.1) ∧
      DirectSum.IsInternal (fun n : spinWeightSupport (diracSpin2RepMinus p q k) ↦
        spinWeightSpace (diracSpin2RepMinus p q k) n.1) ∧
      spinFourierChar (diracSpin2RepPlus p q k) = shellCharPos p q k ∧
      spinFourierChar (diracSpin2RepMinus p q k) = shellCharNeg p q k ∧
      spinFourierChar (diracSpin2RepPlus p q k) - spinFourierChar (diracSpin2RepMinus p q k) =
        shellCharDiff p q k ∧
      (∀ (hinv : spinFourierChar (diracSpin2RepPlus p q k) -
          spinFourierChar (diracSpin2RepMinus p q k) ∈ RSpinInvariant),
        toRSpinReduced ⟨spinFourierChar (diracSpin2RepPlus p q k) -
          spinFourierChar (diracSpin2RepMinus p q k), hinv⟩ = shellRedDiff p q k) ∧
      torusBivarChar (diracTorusRepPlus p q k) = bivarShellCharPos p q k ∧
      torusBivarChar (diracTorusRepMinus p q k) = bivarShellCharNeg p q k ∧
      torusBivarChar (diracTorusRepPlus p q k) - torusBivarChar (diracTorusRepMinus p q k) =
        bivarShellCharDiff p q k ∧
      spinFourierChar (diracSphereSpin2RepPlus p q k) = shellCharPos p q k ∧
      spinFourierChar (diracSphereSpin2RepMinus p q k) = shellCharNeg p q k := by
  obtain ⟨hdecP, htorP, _, hfinP⟩ := diracEigenspacePlus_weight_decomposition p hp q k
  obtain ⟨hdecM, htorM, _, hfinM⟩ := diracEigenspaceMinus_weight_decomposition p hp q k
  have hcharP : spinFourierChar (diracSpin2RepPlus p q k) = shellCharPos p q k := by
    refine LaurentPolynomial.ext fun n ↦ ?_
    rw [spinFourierChar_coeff, hfinP n, shellCharPos_def, shell_coeff_eq_card_filter]
  have hcharM : spinFourierChar (diracSpin2RepMinus p q k) = shellCharNeg p q k := by
    refine LaurentPolynomial.ext fun n ↦ ?_
    rw [spinFourierChar_coeff, hfinM n, shellCharNeg_def, shell_coeff_eq_card_filter]
  have hdiff : spinFourierChar (diracSpin2RepPlus p q k) -
      spinFourierChar (diracSpin2RepMinus p q k) = shellCharDiff p q k := by
    rw [hcharP, hcharM, shellCharDiff_def]
  have hred : ∀ (hinv : spinFourierChar (diracSpin2RepPlus p q k) -
      spinFourierChar (diracSpin2RepMinus p q k) ∈ RSpinInvariant),
      toRSpinReduced ⟨spinFourierChar (diracSpin2RepPlus p q k) -
        spinFourierChar (diracSpin2RepMinus p q k), hinv⟩ = shellRedDiff p q k := fun _ ↦ by
    rw [shellRedDiff_def]; congr 1; exact Subtype.ext hdiff
  have hoddP : HasOddSpinWeights (diracSpin2RepPlus p q k) :=
    (HasOddSpinWeights_iff _).mpr fun n hn ↦ by
      rw [mem_spinWeightSupport] at hn
      have hne : Module.finrank ℂ (spinWeightSpace (diracSpin2RepPlus p q k) n) ≠ 0 :=
        fun h0 ↦ hn (Submodule.finrank_eq_zero.mp h0)
      rw [hfinP n] at hne
      have hex : ∃ r ∈ Finset.range (k + 1),
          ((posParityShell p q k r).filter fun a ↦ a.1 = n).card ≠ 0 := by
        by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
      obtain ⟨r, _, hcard⟩ := hex
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      rw [Finset.mem_filter, mem_posParityShell] at ha
      exact ha.2 ▸ ha.1.1
  have hoddM : HasOddSpinWeights (diracSpin2RepMinus p q k) :=
    (HasOddSpinWeights_iff _).mpr fun n hn ↦ by
      rw [mem_spinWeightSupport] at hn
      have hne : Module.finrank ℂ (spinWeightSpace (diracSpin2RepMinus p q k) n) ≠ 0 :=
        fun h0 ↦ hn (Submodule.finrank_eq_zero.mp h0)
      rw [hfinM n] at hne
      have hex : ∃ r ∈ Finset.range (k + 1),
          ((negParityShell p q k r).filter fun a ↦ a.1 = n).card ≠ 0 := by
        by_contra hno; push Not at hno; exact hne (Finset.sum_eq_zero hno)
      obtain ⟨r, _, hcard⟩ := hex
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
      rw [Finset.mem_filter, mem_negParityShell] at ha
      exact ha.2 ▸ ha.1.1
  have hbP : torusBivarChar (diracTorusRepPlus p q k) = bivarShellCharPos p q k := by
    refine LaurentPolynomial.bivariate_ext fun a₁ a₂ ↦ ?_
    rw [torusBivarChar_coeff, htorP a₁ a₂, bivarShellCharPos_def, bivarShell_coeff_coeff]
    · simp
    · intro r _ a ha; exact ((mem_posParityShell p q k r a).mp ha).2.2.2.1
  have hbM : torusBivarChar (diracTorusRepMinus p q k) = bivarShellCharNeg p q k := by
    refine LaurentPolynomial.bivariate_ext fun a₁ a₂ ↦ ?_
    rw [torusBivarChar_coeff, htorM a₁ a₂, bivarShellCharNeg_def, bivarShell_coeff_coeff]
    · simp
    · intro r _ a ha; exact ((mem_negParityShell p q k r a).mp ha).2.2.2.1
  have hsP : spinFourierChar (diracSphereSpin2RepPlus p q k) = shellCharPos p q k := by
    rw [← hcharP]
    refine (spinFourierChar_eq_of_equiv (diracSpin2RepPlus p q k)
      (diracSphereSpin2RepPlus p q k) (diracHarmonicEquivSpherePlus p q k) fun g x ↦ ?_).symm
    rw [diracSpin2RepPlus_def, diracSphereSpin2RepPlus_def]
    exact diracHarmonicEquivSpherePlus_intertwines p q k (spin2ToTorus g) x
  have hsM : spinFourierChar (diracSphereSpin2RepMinus p q k) = shellCharNeg p q k := by
    rw [← hcharM]
    refine (spinFourierChar_eq_of_equiv (diracSpin2RepMinus p q k)
      (diracSphereSpin2RepMinus p q k) (diracHarmonicEquivSphereMinus p q k) fun g x ↦ ?_).symm
    rw [diracSpin2RepMinus_def, diracSphereSpin2RepMinus_def]
    exact diracHarmonicEquivSphereMinus_intertwines p q k (spin2ToTorus g) x
  have hspP : DirectSum.IsInternal (fun n : spinWeightSupport (diracSpin2RepPlus p q k) ↦
      spinWeightSpace (diracSpin2RepPlus p q k) n.1) := by
    refine spinWeightSpace_isInternal_support (diracSpin2RepPlus p q k) ?_
    rw [diracSpin2RepPlus_def]
    exact spinWeightSpace_isInternal_of_torus (diracTorusRepPlus p q k) hdecP
  have hspM : DirectSum.IsInternal (fun n : spinWeightSupport (diracSpin2RepMinus p q k) ↦
      spinWeightSpace (diracSpin2RepMinus p q k) n.1) := by
    refine spinWeightSpace_isInternal_support (diracSpin2RepMinus p q k) ?_
    rw [diracSpin2RepMinus_def]
    exact spinWeightSpace_isInternal_of_torus (diracTorusRepMinus p q k) hdecM
  exact ⟨hoddP, hoddM, hspP, hspM,
    hcharP, hcharM, hdiff, hred, hbP, hbM, by rw [hbP, hbM, bivarShellCharDiff_def], hsP, hsM⟩

/-- Application of Proposition (`§2.1`, `spin_cover_target_character`) to the genuine Dirac
eigenspaces `DiracEigenspacePlus p q k` and `DiracEigenspaceMinus p q k`. -/
theorem diracEigenspaces_spin_cover_target (p : ℕ) (hp : Odd p) (q : (ZMod p)ˣ) (k : ℕ) :
    (∀ v : DiracEigenspacePlus p q k, diracSpin2RepPlus p q k spin2NegOne v = -v) ∧
      (∀ v : DiracEigenspaceMinus p q k, diracSpin2RepMinus p q k spin2NegOne v = -v) ∧
      (∀ n : ℤ, (spinFourierChar (diracSpin2RepPlus p q k)).coeff n ≠ 0 → Odd n) ∧
      (∀ n : ℤ, (spinFourierChar (diracSpin2RepMinus p q k)).coeff n ≠ 0 → Odd n) ∧
      (spinFourierChar (diracSpin2RepPlus p q k) ∈ RSpinInvariant ∧
        spinFourierChar (diracSpin2RepMinus p q k) ∈ RSpinInvariant) ∧
      toRSpinReduced ⟨spinFourierChar (diracSpin2RepPlus p q k) -
        spinFourierChar (diracSpin2RepMinus p q k),
        RSpinInvariant.sub_mem
          (Eq.mpr (congrArg (· ∈ RSpinInvariant)
              (spin_fourier_character_formula p hp q k).2.2.2.2.1)
            (shellCharPos_mem_invariant p q k))
          (Eq.mpr (congrArg (· ∈ RSpinInvariant)
              (spin_fourier_character_formula p hp q k).2.2.2.2.2.1)
            (shellCharNeg_mem_invariant p q k))⟩ =
        shellRedDiff p q k := by
  obtain ⟨hoddP, hoddM, hspP, hspM, hcP, hcM, _, hred, _⟩ :=
    spin_fourier_character_formula p hp q k
  have h1 := spin_cover_target_character (diracSpin2RepPlus p q k) hspP hoddP
  have h2 := spin_cover_target_character (diracSpin2RepMinus p q k) hspM hoddM
  exact ⟨h1.1, h2.1, h1.2.1, h2.2.1,
    ⟨hcP ▸ shellCharPos_mem_invariant p q k, hcM ▸ shellCharNeg_mem_invariant p q k⟩, hred _⟩

/-- **Classical lens-space homotopy-equivalence and non-homeomorphism congruences (`§6.1`,
`OP1_submit_cleaned.tex:2301–2306`).**
For `L(25, 4)` and `L(25, 9)`, `4 · 9 ≡ 6² (mod 25)` while `-4 ≡ 21`, `4⁻¹ ≡ 19`, `-4⁻¹ ≡ 6`
modulo `25`, so `9 ∉ {-4, 4⁻¹, -4⁻¹}` in `(ℤ/25ℤ)ˣ`. -/
theorem L25_homotopy_equivalence_congruence :
    let q₁ : (ZMod 25)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let q₂ : (ZMod 25)ˣ := ZMod.unitOfCoprime 9 (by decide)
    4 * 9 ≡ 6 ^ 2 [MOD 25] ∧ (q₁ : ZMod 25) * (q₂ : ZMod 25) = 6 ^ 2 ∧
      ((-q₁ : (ZMod 25)ˣ) : ZMod 25) = 21 ∧ ((q₁⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 19 ∧
      ((-q₁⁻¹ : (ZMod 25)ˣ) : ZMod 25) = 6 ∧ q₂ ≠ -q₁ ∧ q₂ ≠ q₁⁻¹ ∧ q₂ ≠ -q₁⁻¹ := by
  intro q₁ q₂
  have hinv : q₁⁻¹ = ZMod.unitOfCoprime 19 (by decide) := by
    symm; apply eq_inv_of_mul_eq_one_left; apply Units.ext
    simp only [q₁, Units.val_mul, Units.val_one, ZMod.coe_unitOfCoprime]; decide
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [q₁, q₂, ZMod.coe_unitOfCoprime]; decide
  · simp only [q₁, Units.val_neg, ZMod.coe_unitOfCoprime]; decide
  · rw [hinv, ZMod.coe_unitOfCoprime]; decide
  · rw [Units.val_neg, hinv, ZMod.coe_unitOfCoprime]; decide
  · intro h; have hc := congrArg Units.val h
    simp only [q₁, q₂, Units.val_neg, ZMod.coe_unitOfCoprime] at hc; exact absurd hc (by decide)
  · intro h; have hc := congrArg Units.val h
    rw [hinv, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hc; exact absurd hc (by decide)
  · intro h; have hc := congrArg Units.val h
    rw [Units.val_neg, hinv, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime] at hc
    exact absurd hc (by decide)

end Papers.arxiv_2606_06403
