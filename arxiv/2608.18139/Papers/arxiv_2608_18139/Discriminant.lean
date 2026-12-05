module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.GroupInvariants

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Reflections, Hyperplane Stabilizers, and Discriminant of $G(r, n)$

This module formalizes the reflection classification, hyperplane stabilizers, and discriminant
factorization, together with the denominator-divisibility properties used for Ore localization
in Section 6.1 of `arXiv:2608.18139`, all under standard Lean axioms: coordinate scalings
`grnScaleRefl` ($t_i^{(\zeta)}$), monomial transpositions `grnSwapRefl`
($\tau_{ij}^{(\zeta)}$), reflection classification `mem_grnGroup_isReflection_iff`, hyperplane
stabilizers (`coordHyperplane`, `swapHyperplane`, `stabilizer_coordHyperplane`,
`stabilizer_swapHyperplane`), and the discriminant `discGrn` with nonzeroness, hyperplane-power
factorization, denominator divisibility, zero-locus characterizations, and $G(r, n)$-stability.

## Main declarations

- `grnScaleRefl`, `grnSwapRefl`, `grnScaleRefl_mem_grnGroup`, `grnSwapRefl_mem_grnGroup`,
  `isReflection_grnScaleRefl`, `isReflection_grnSwapRefl`, `grnSwapRefl_sq`,
  `orderOf_grnScaleRefl`, `orderOf_grnSwapRefl`, `mem_grnGroup_isReflection_iff`.
- `coordHyperplane`, `swapHyperplane`, `coordHyperplaneStabilizer`, `swapHyperplaneStabilizer`,
  `stabilizer_coordHyperplane`, `stabilizer_swapHyperplane`.
- `discGrn`, `discGrn_ne_zero`, `prod_rootsOfUnity_X_sub_C_mul_X`,
  `discGrn_eq_hyperplane_prod`, `X_pow_sub_one_dvd_discGrn`, `X_pow_sub_X_pow_dvd_discGrn`,
  `eval_discGrn_ne_zero_of_mem_distinctPowDomain`, `eval_discGrn_ne_zero_iff`,
  `eval_discGrn_one_ne_zero_iff`, `zeroLocus_discGrn_grnStable`.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 6.1):
  - `\label{lem:disc}`: `grnScaleRefl`, `grnSwapRefl`, `mem_grnGroup_isReflection_iff`,
    `stabilizer_coordHyperplane`, `stabilizer_swapHyperplane`, `discGrn`,
    `discGrn_eq_hyperplane_prod`.
  - `\label{cor:weyl}` (denominator divisibility): `X_pow_sub_one_dvd_discGrn`,
    `X_pow_sub_X_pow_dvd_discGrn`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section Reflections

/-- Single-coordinate scaling reflection $t_i^{(\zeta)} : x_i \mapsto \zeta x_i$ in
$G(r, n)$. -/
def grnScaleRefl (n r : ℕ) (i : Fin n) (ζ : rootsOfUnity r ℂ) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  ComplexReflectionGroup.coordScaleLinearEquiv i (ζ : ℂˣ)

theorem grnScaleRefl_def (n r : ℕ) (i : Fin n) (ζ : rootsOfUnity r ℂ) :
    grnScaleRefl n r i ζ = ComplexReflectionGroup.coordScaleLinearEquiv i (ζ : ℂˣ) := rfl
@[simp, grind =]
theorem grnScaleRefl_apply (n r : ℕ) (i : Fin n) (ζ : rootsOfUnity r ℂ)
    (v : Fin n → ℂ) (j : Fin n) :
    grnScaleRefl n r i ζ v j = (if j = i then ((ζ : ℂˣ) : ℂ) else 1) * v j :=
  ComplexReflectionGroup.coordScaleLinearEquiv_apply i (ζ : ℂˣ) v j
@[simp] theorem grnScaleRefl_one (n r : ℕ) (i : Fin n) :
    grnScaleRefl n r i 1 = 1 := by ext v j; simp
@[simp] theorem grnScaleRefl_mul (n r : ℕ) (i : Fin n) (ζ η : rootsOfUnity r ℂ) :
    grnScaleRefl n r i ζ * grnScaleRefl n r i η = grnScaleRefl n r i (ζ * η) := by
  ext v j; simp only [mul_apply_eq_comp, grnScaleRefl_apply]
  by_cases hj : j = i <;> simp [hj, mul_assoc]
theorem grnScaleRefl_pow (n r : ℕ) (i : Fin n) (ζ : rootsOfUnity r ℂ) (m : ℕ) :
    grnScaleRefl n r i ζ ^ m = grnScaleRefl n r i (ζ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, grnScaleRefl_mul, ← pow_succ]
theorem grnScaleRefl_injective (n r : ℕ) (i : Fin n) :
    Function.Injective (grnScaleRefl n r i) := fun _ _ h ↦ Subtype.ext <| Units.ext <| by
  simpa using congrFun (LinearEquiv.congr_fun h (Pi.single i (1 : ℂ))) i

/-- Monomial transposition reflection $\tau_{ij}^{(\zeta)} : x_i \mapsto \zeta x_j,\;
x_j \mapsto \zeta^{-1} x_i$ in $G(r, n)$. -/
def grnSwapRefl (n r : ℕ) (i j : Fin n) (ζ : rootsOfUnity r ℂ) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  ComplexReflectionGroup.monomialSwapLinearEquiv i j (ζ : ℂˣ)
theorem grnSwapRefl_def (n r : ℕ) (i j : Fin n) (ζ : rootsOfUnity r ℂ) :
    grnSwapRefl n r i j ζ = ComplexReflectionGroup.monomialSwapLinearEquiv i j (ζ : ℂˣ) := rfl
@[simp, grind =]
theorem grnSwapRefl_apply (n r : ℕ) (i j : Fin n) (ζ : rootsOfUnity r ℂ)
    (v : Fin n → ℂ) (k : Fin n) :
    grnSwapRefl n r i j ζ v k =
      if k = j then (((ζ : ℂˣ)⁻¹ : ℂˣ) : ℂ) * v i
      else if k = i then ((ζ : ℂˣ) : ℂ) * v j else v k :=
  ComplexReflectionGroup.monomialSwapLinearEquiv_apply i j (ζ : ℂˣ) v k
@[grind =]
theorem grnSwapRefl_apply_of_ne {n r : ℕ} {i j : Fin n} (hij : i ≠ j) (ζ : rootsOfUnity r ℂ)
    (v : Fin n → ℂ) (k : Fin n) :
    grnSwapRefl n r i j ζ v k =
      if k = i then ((ζ : ℂˣ) : ℂ) * v j
      else if k = j then (((ζ : ℂˣ)⁻¹ : ℂˣ) : ℂ) * v i else v k :=
  ComplexReflectionGroup.monomialSwapLinearEquiv_apply_of_ne hij (ζ : ℂˣ) v k

/-- Every coordinate-scaling element `grnScaleRefl n r i ζ` belongs to $G(r, n)$. -/
theorem grnScaleRefl_mem_grnGroup {n r : ℕ} (i : Fin n) (ζ : rootsOfUnity r ℂ) :
    grnScaleRefl n r i ζ ∈ grnGroup n r := coordScaleLinearEquiv_mem_grnGroup i ζ
/-- Every monomial transposition `grnSwapRefl n r i j ζ` belongs to $G(r, n)$. -/
theorem grnSwapRefl_mem_grnGroup {n r : ℕ} (i j : Fin n) (ζ : rootsOfUnity r ℂ) :
    grnSwapRefl n r i j ζ ∈ grnGroup n r := by
  refine mem_grnGroup_iff.mpr
    ⟨Function.update (Function.update (1 : Fin n → rootsOfUnity r ℂ) i ζ) j ζ⁻¹,
      Equiv.swap i j, ?_⟩
  rw [grnSwapRefl_def, ComplexReflectionGroup.monomialSwapLinearEquiv_def]; congr 1; ext k
  rcases eq_or_ne k j with rfl | hkj <;> [simp; rcases eq_or_ne k i with rfl | hki <;> simp [*]]
/-- For $\zeta \neq 1$, `grnScaleRefl n r i ζ` is a linear reflection. -/
theorem isReflection_grnScaleRefl {n r : ℕ} (i : Fin n) {ζ : rootsOfUnity r ℂ} (hζ : ζ ≠ 1) :
    (grnScaleRefl n r i ζ).IsReflection :=
  ComplexReflectionGroup.isReflection_coordScaleLinearEquiv (fun h ↦ hζ (Subtype.ext h))
/-- For $i \neq j$, `grnSwapRefl n r i j ζ` is a linear reflection. -/
theorem isReflection_grnSwapRefl {n r : ℕ} {i j : Fin n} (hij : i ≠ j) (ζ : rootsOfUnity r ℂ) :
    (grnSwapRefl n r i j ζ).IsReflection :=
  ComplexReflectionGroup.isReflection_monomialSwapLinearEquiv hij (ζ : ℂˣ)
/-- Every monomial transposition $\tau_{ij}^{(\zeta)}$ ($i \neq j$) is an involution. -/
theorem grnSwapRefl_sq {n r : ℕ} {i j : Fin n} (hij : i ≠ j) (ζ : rootsOfUnity r ℂ) :
    grnSwapRefl n r i j ζ ^ 2 = 1 := by
  rw [sq]; ext v k
  simp only [mul_apply_eq_comp, grnSwapRefl_apply_of_ne hij, FunLike.coe_one_eq_id, id_eq]
  rcases eq_or_ne k i with rfl | hki <;>
    [simp [hij.symm]; rcases eq_or_ne k j with rfl | hkj <;> simp [*]]
/-- The order of $t_i^{(\zeta)}$ in $\mathrm{GL}_n(\mathbb{C})$ equals the order of $\zeta$ in
$\mu_r(\mathbb{C})$. -/
theorem orderOf_grnScaleRefl {n r : ℕ} (i : Fin n) (ζ : rootsOfUnity r ℂ) :
    orderOf (grnScaleRefl n r i ζ) = orderOf ζ :=
  orderOf_eq_orderOf_iff.mpr fun m ↦ by
    rw [grnScaleRefl_pow, ← grnScaleRefl_one n r i, (grnScaleRefl_injective n r i).eq_iff]
/-- Every monomial transposition $\tau_{ij}^{(\zeta)}$ ($i \neq j$) has order $2$. -/
theorem orderOf_grnSwapRefl {n r : ℕ} {i j : Fin n} (hij : i ≠ j) (ζ : rootsOfUnity r ℂ) :
    orderOf (grnSwapRefl n r i j ζ) = 2 :=
  orderOf_eq_prime (grnSwapRefl_sq hij ζ) (isReflection_grnSwapRefl hij ζ).ne_one

private lemma exists_smul_eq_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (hS : Module.finrank ℂ S = 1) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ S) (hv₁0 : v₁ ≠ 0) (hv₂ : v₂ ∈ S) : ∃ α : ℂ, v₂ = α • v₁ := by
  obtain ⟨⟨r, _⟩, _, hspan⟩ := finrank_eq_one_iff'.mp hS
  obtain ⟨c₁, hc₁⟩ := hspan ⟨v₁, hv₁⟩; obtain ⟨c₂, hc₂⟩ := hspan ⟨v₂, hv₂⟩
  have h1 : c₁ • r = v₁ := congrArg Subtype.val hc₁
  have h2 : c₂ • r = v₂ := congrArg Subtype.val hc₂
  have hc₁0 : c₁ ≠ 0 := fun h ↦ hv₁0 (by rw [← h1, h, zero_smul])
  exact ⟨c₂ * c₁⁻¹, by rw [← h2, ← h1, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁0, mul_one]⟩

private lemma monomialLinearEquiv_eq_grnSwapRefl {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    {σ : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a ≠ b) (hσ : σ = Equiv.swap a b)
    (hprod : (u a : ℂˣ) * (u b : ℂˣ) = 1) (hout : ∀ k, k ≠ a → k ≠ b → u k = 1) :
    ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) σ =
      grnSwapRefl n r a b (u a) := by
  ext v k; rw [grnSwapRefl_apply_of_ne hab]
  simp only [ComplexReflectionGroup.monomialLinearEquiv_apply, hσ, Equiv.Perm.inv_def,
    Equiv.symm_swap]
  rcases eq_or_ne k a with rfl | hka; · simp
  rcases eq_or_ne k b with rfl | hkb
  · simp [inv_eq_of_mul_eq_one_right hprod, hka]
  · simp [hout k hka hkb, Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]

private lemma grn_isReflection_of_perm_eq_one {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    (hrefl : (ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) 1).IsReflection) :
    ∃ (i : Fin n) (ζ : rootsOfUnity r ℂ), ζ ≠ 1 ∧
      ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) 1 =
        grnScaleRefl n r i ζ := by
  set g := ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) (1 : Equiv.Perm (Fin n))
  have hS : Module.finrank ℂ (LinearMap.range (LinearMap.id - g.toLinearMap)) = 1 :=
    (LinearEquiv.isReflection_iff g).mp hrefl
  let w : Fin n → (Fin n → ℂ) := fun k ↦ Pi.single k 1 - g (Pi.single k 1)
  have hw : ∀ k, w k ∈ LinearMap.range (LinearMap.id - g.toLinearMap) :=
    fun k ↦ ⟨Pi.single k 1, rfl⟩
  have hwk_diag : ∀ k, w k k = 1 - ((u k : ℂˣ) : ℂ) := fun k ↦ by simp [w, g]
  have hwk_off : ∀ {k m}, m ≠ k → w k m = 0 := fun {k m} hmk ↦ by simp [w, g, hmk]
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 1 := by
    by_contra h; push Not at h; exact hrefl.ne_one (by ext v k; simp [g, h k])
  have hwi0 : w i ≠ 0 := fun h0 ↦ hi <| Subtype.ext <| Units.ext <| by
    have hval := congrFun h0 i; rw [hwk_diag i, Pi.zero_apply, sub_eq_zero] at hval; exact hval.symm
  have huk1 : ∀ k, k ≠ i → u k = 1 := fun k hki ↦ by
    obtain ⟨α, hα⟩ := exists_smul_eq_of_finrank_one hS (hw i) hwi0 (hw k)
    have hk := congrFun hα k
    rw [hwk_diag k, Pi.smul_apply, hwk_off hki, smul_zero, sub_eq_zero] at hk
    exact Subtype.ext (Units.ext hk.symm)
  refine ⟨i, u i, hi, ?_⟩
  ext v k; rcases eq_or_ne k i with rfl | hki <;> [simp [g]; simp [g, huk1 k hki, hki]]

private lemma grn_isReflection_of_perm_ne_one {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1)
    (hrefl : (ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ).IsReflection) :
    ∃ (i j : Fin n) (ζ : rootsOfUnity r ℂ), i < j ∧
      ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) σ =
        grnSwapRefl n r i j ζ := by
  set g := ComplexReflectionGroup.monomialLinearEquiv (fun k ↦ (u k : ℂˣ)) σ
  have hS : Module.finrank ℂ (LinearMap.range (LinearMap.id - g.toLinearMap)) = 1 :=
    (LinearEquiv.isReflection_iff g).mp hrefl
  let w : Fin n → (Fin n → ℂ) := fun k ↦ Pi.single k 1 - g (Pi.single k 1)
  have hw : ∀ k, w k ∈ LinearMap.range (LinearMap.id - g.toLinearMap) :=
    fun k ↦ ⟨Pi.single k 1, rfl⟩
  have hwc : ∀ k m, w k m =
      (if m = k then (1 : ℂ) else 0) - (if m = σ k then ((u (σ k) : ℂˣ) : ℂ) else 0) :=
    fun k m ↦ by simp [w, g, ComplexReflectionGroup.monomialLinearEquiv_single, Pi.single_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, σ i₀ ≠ i₀ := by by_contra h; push Not at h; exact hσ (Equiv.ext h)
  let j₀ := σ i₀
  have hij₀ : i₀ ≠ j₀ := hi₀.symm
  have hj₀_move : σ j₀ ≠ j₀ := fun h ↦ hij₀ (σ.injective h.symm)
  have hwi₀0 : w i₀ ≠ 0 := fun h0 ↦ by have h := congrFun h0 i₀; simp [hwc, hi₀.symm] at h
  obtain ⟨α, hα⟩ := exists_smul_eq_of_finrank_one hS (hw i₀) hwi₀0 (hw j₀)
  have hσj₀ : σ j₀ = i₀ := by
    by_contra hne; have hval := congrFun hα (σ j₀); simp [hwc, hj₀_move, hne, hij₀.symm] at hval
  have hfix : ∀ k, k ≠ i₀ → k ≠ j₀ → σ k = k ∧ u k = 1 := fun k hki hkj ↦ by
    obtain ⟨β, hβ⟩ := exists_smul_eq_of_finrank_one hS (hw i₀) hwi₀0 (hw k)
    have hkj' : k ≠ σ i₀ := hkj; have hk := congrFun hβ k
    simp only [hwc, hki, hkj', ↓reduceIte, sub_self, Pi.smul_apply, smul_eq_mul, mul_zero] at hk
    have hσk : σ k = k := by by_contra hne; simp [Ne.symm hne] at hk
    refine ⟨hσk, Subtype.ext (Units.ext ?_)⟩
    rw [hσk] at hk; simp only [↓reduceIte, sub_eq_zero] at hk; exact hk.symm
  have hprod : (u i₀ : ℂˣ) * (u j₀ : ℂˣ) = 1 := by
    have hi : -((u i₀ : ℂˣ) : ℂ) = α := by
      simpa [hwc, hσj₀, hij₀, hij₀.symm, j₀] using congrFun hα i₀
    have hj : (1 : ℂ) = -(α * ((u j₀ : ℂˣ) : ℂ)) := by
      simpa [hwc, hσj₀, hij₀, hij₀.symm, j₀] using congrFun hα j₀
    rw [← hi, neg_mul, neg_neg] at hj; exact Units.ext hj.symm
  have hσ_eq : σ = Equiv.swap i₀ j₀ := Equiv.ext fun k ↦ by
    rcases eq_or_ne k i₀ with rfl | hki; · simp [j₀]
    rcases eq_or_ne k j₀ with rfl | hkj <;>
      [simp [hσj₀]; simp [(hfix k hki hkj).1, Equiv.swap_apply_of_ne_of_ne hki hkj]]
  rcases lt_or_gt_of_ne hij₀ with hlt | hgt
  · exact ⟨i₀, j₀, u i₀, hlt,
      monomialLinearEquiv_eq_grnSwapRefl u hij₀ hσ_eq hprod fun k h1 h2 ↦ (hfix k h1 h2).2⟩
  · exact ⟨j₀, i₀, u j₀, hgt,
      monomialLinearEquiv_eq_grnSwapRefl u hij₀.symm (hσ_eq.trans (Equiv.swap_comm i₀ j₀))
        ((mul_comm (u j₀ : ℂˣ) (u i₀ : ℂˣ)).trans hprod) (fun k h1 h2 ↦ (hfix k h2 h1).2)⟩

/-- Classification of reflections in $G(r, n)$: an element $g \in G(r, n)$ is a complex linear
reflection if and only if it is either a coordinate scaling $t_i^{(\zeta)}$ ($\zeta \neq 1$) or a
monomial transposition $\tau_{ij}^{(\zeta)}$ ($i < j$). -/
theorem mem_grnGroup_isReflection_iff {n r : ℕ} {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} :
    g ∈ grnGroup n r ∧ g.IsReflection ↔
      (∃ (i : Fin n) (ζ : rootsOfUnity r ℂ), ζ ≠ 1 ∧ g = grnScaleRefl n r i ζ) ∨
        (∃ (i j : Fin n) (ζ : rootsOfUnity r ℂ), i < j ∧ g = grnSwapRefl n r i j ζ) := by
  refine ⟨fun ⟨hg, hrefl⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
    by_cases hσ : σ = 1
    · subst hσ; exact Or.inl (grn_isReflection_of_perm_eq_one u hrefl)
    · exact Or.inr (grn_isReflection_of_perm_ne_one u hσ hrefl)
  · rcases h with ⟨i, ζ, hζ, rfl⟩ | ⟨i, j, ζ, hij, rfl⟩
    · exact ⟨grnScaleRefl_mem_grnGroup i ζ, isReflection_grnScaleRefl i hζ⟩
    · exact ⟨grnSwapRefl_mem_grnGroup i j ζ, isReflection_grnSwapRefl hij.ne ζ⟩

end Reflections

section HyperplanesAndStabilizers

/-- Coordinate reflecting hyperplane $\{x \in \mathbb{C}^n \mid x_i = 0\}$. -/
def coordHyperplane (n : ℕ) (i : Fin n) : Set (Fin n → ℂ) := {x | x i = 0}
@[simp, grind =] theorem mem_coordHyperplane_iff {n : ℕ} {i : Fin n} {x : Fin n → ℂ} :
    x ∈ coordHyperplane n i ↔ x i = 0 := Iff.rfl

/-- Diagonal monomial reflecting hyperplane $\{x \in \mathbb{C}^n \mid x_i = \zeta x_j\}$. -/
def swapHyperplane (n : ℕ) (i j : Fin n) (ζ : ℂ) : Set (Fin n → ℂ) := {x | x i = ζ * x j}
@[simp, grind =] theorem mem_swapHyperplane_iff {n : ℕ} {i j : Fin n} {ζ : ℂ} {x : Fin n → ℂ} :
    x ∈ swapHyperplane n i j ζ ↔ x i = ζ * x j := Iff.rfl

/-- Pointwise stabilizer subgroup of `coordHyperplane n i` inside $G(r, n)$. -/
def coordHyperplaneStabilizer (n r : ℕ) (i : Fin n) :
    Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) where
  carrier := {g ∈ grnGroup n r | ∀ x ∈ coordHyperplane n i, g x = x}
  one_mem' := ⟨(grnGroup n r).one_mem, fun _ _ ↦ rfl⟩
  mul_mem' := fun ⟨hgG, hg⟩ ⟨hhG, hh⟩ ↦
    ⟨(grnGroup n r).mul_mem hgG hhG, fun x hx ↦ by simp [mul_apply_eq_comp, hh x hx, hg x hx]⟩
  inv_mem' := fun {g} ⟨hgG, hg⟩ ↦
    ⟨(grnGroup n r).inv_mem hgG, fun x hx ↦ g.injective (by simp [hg x hx])⟩
@[simp, grind =] theorem mem_coordHyperplaneStabilizer_iff {n r : ℕ} {i : Fin n}
    {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} :
    g ∈ coordHyperplaneStabilizer n r i ↔
      g ∈ grnGroup n r ∧ ∀ x ∈ coordHyperplane n i, g x = x := Iff.rfl

private lemma mem_grnGroup_fix_outside {n r : ℕ} {u : Fin n → rootsOfUnity r ℂ}
    {σ : Equiv.Perm (Fin n)} (k : Fin n)
    (hfix : ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ
      (Pi.single k 1) = Pi.single k 1) : σ k = k ∧ u k = 1 := by
  have h1 := congrFun hfix (σ k)
  rw [ComplexReflectionGroup.monomialLinearEquiv_single, Pi.single_eq_same, mul_one] at h1
  have hσk : σ k = k := by
    by_contra hne; rw [Pi.single_eq_of_ne hne] at h1; exact (u (σ k) : ℂˣ).ne_zero h1
  refine ⟨hσk, Subtype.ext (Units.ext ?_)⟩; rwa [hσk, Pi.single_eq_same] at h1

theorem mem_coordHyperplaneStabilizer_iff_exists {n r : ℕ} {i : Fin n}
    {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} :
    g ∈ coordHyperplaneStabilizer n r i ↔ ∃ ζ : rootsOfUnity r ℂ, grnScaleRefl n r i ζ = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases mem_grnGroup_iff.mp hg.1 with ⟨u, σ, hgu⟩
    have hother : ∀ j, j ≠ i → σ j = j ∧ u j = 1 := fun j hji ↦
      mem_grnGroup_fix_outside j (hgu.symm ▸ hg.2 (Pi.single j 1) (by simp [hji.symm]))
    have hσ : σ = 1 := Equiv.ext fun k ↦ by
      rcases eq_or_ne k i with rfl | hki
      · by_contra hne; exact hne (σ.injective (hother (σ k) hne).1)
      · exact (hother k hki).1
    refine ⟨u i, ?_⟩; rw [← hgu, hσ]; ext v k
    rcases eq_or_ne k i with rfl | hki <;> [simp; simp [(hother k hki).2, hki]]
  · rintro ⟨ζ, rfl⟩
    exact ⟨grnScaleRefl_mem_grnGroup i ζ, fun x hx ↦ by
      ext k; rcases eq_or_ne k i with rfl | hki <;>
        [simp [mem_coordHyperplane_iff.mp hx]; simp [hki]]⟩

/-- Group isomorphism $\mu_r(\mathbb{C}) \simeq^* \mathrm{Stab}_{G(r, n)}(\{x_i = 0\})$. -/
noncomputable def coordHyperplaneStabilizerMulEquiv (n r : ℕ) (i : Fin n) :
    rootsOfUnity r ℂ ≃* coordHyperplaneStabilizer n r i where
  toFun ζ := ⟨grnScaleRefl n r i ζ, mem_coordHyperplaneStabilizer_iff_exists.mpr ⟨ζ, rfl⟩⟩
  invFun g := Classical.choose (mem_coordHyperplaneStabilizer_iff_exists.mp g.2)
  left_inv ζ := grnScaleRefl_injective n r i (Classical.choose_spec
    (mem_coordHyperplaneStabilizer_iff_exists.mp
      (mem_coordHyperplaneStabilizer_iff_exists.mpr ⟨ζ, rfl⟩)))
  right_inv g :=
    Subtype.ext (Classical.choose_spec (mem_coordHyperplaneStabilizer_iff_exists.mp g.2))
  map_mul' ζ η := Subtype.ext (grnScaleRefl_mul n r i ζ η).symm

/-- Pointwise stabilizer subgroup of `swapHyperplane n i j ζ` inside $G(r, n)$. -/
def swapHyperplaneStabilizer (n r : ℕ) (i j : Fin n) (ζ : ℂ) :
    Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) where
  carrier := {g ∈ grnGroup n r | ∀ x ∈ swapHyperplane n i j ζ, g x = x}
  one_mem' := ⟨(grnGroup n r).one_mem, fun _ _ ↦ rfl⟩
  mul_mem' := fun ⟨hgG, hg⟩ ⟨hhG, hh⟩ ↦
    ⟨(grnGroup n r).mul_mem hgG hhG, fun x hx ↦ by simp [mul_apply_eq_comp, hh x hx, hg x hx]⟩
  inv_mem' := fun {g} ⟨hgG, hg⟩ ↦
    ⟨(grnGroup n r).inv_mem hgG, fun x hx ↦ g.injective (by simp [hg x hx])⟩
@[simp, grind =] theorem mem_swapHyperplaneStabilizer_iff {n r : ℕ} {i j : Fin n} {ζ : ℂ}
    {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} :
    g ∈ swapHyperplaneStabilizer n r i j ζ ↔
      g ∈ grnGroup n r ∧ ∀ x ∈ swapHyperplane n i j ζ, g x = x := Iff.rfl

/-- Pointwise stabilizer of $\{x_i = 0\}$: for $r \ge 1$, the pointwise stabilizer of
`coordHyperplane n i` in $G(r, n)$ equals $\{t_i^{(\zeta)} : \zeta \in \mu_r\}$ and has
cardinality $r$. -/
theorem stabilizer_coordHyperplane {n r : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    {g ∈ grnGroup n r | ∀ x ∈ coordHyperplane n i, g x = x} =
        Set.range (fun ζ : rootsOfUnity r ℂ ↦ grnScaleRefl n r i ζ) ∧
      Nat.card (coordHyperplaneStabilizer n r i) = r := by
  have : NeZero r := ⟨by omega⟩
  refine ⟨by ext g; exact mem_coordHyperplaneStabilizer_iff_exists, ?_⟩
  rw [← Nat.card_congr (coordHyperplaneStabilizerMulEquiv n r i).toEquiv,
    Complex.card_rootsOfUnity r]

/-- Pointwise stabilizer of $\{x_i = \zeta_0 x_j\}$: for $i < j$ and
$\zeta_0 \in \mu_r(\mathbb{C})$, the pointwise stabilizer of `swapHyperplane n i j ζ₀` in
$G(r, n)$ equals $\{\mathrm{id}, \tau_{ij}^{(\zeta_0)}\}$ and has cardinality $2$. -/
theorem stabilizer_swapHyperplane {n r : ℕ} {i j : Fin n} (hij : i < j) (ζ₀ : rootsOfUnity r ℂ) :
    {g ∈ grnGroup n r | ∀ x ∈ swapHyperplane n i j ((ζ₀ : ℂˣ) : ℂ), g x = x} =
        {1, grnSwapRefl n r i j ζ₀} ∧
      Nat.card (swapHyperplaneStabilizer n r i j ((ζ₀ : ℂˣ) : ℂ)) = 2 := by
  have heq : {g ∈ grnGroup n r | ∀ x ∈ swapHyperplane n i j ((ζ₀ : ℂˣ) : ℂ), g x = x} =
      {1, grnSwapRefl n r i j ζ₀} := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hg, hfix⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
      have hother : ∀ k, k ≠ i → k ≠ j → σ k = k ∧ u k = 1 := fun k hki hkj ↦
        mem_grnGroup_fix_outside k (hfix (Pi.single k 1) (by simp [hki.symm, hkj.symm]))
      have hi_mem : σ i = i ∨ σ i = j := by
        by_contra hnot; push Not at hnot
        exact hnot.1 (σ.injective (hother (σ i) hnot.1 hnot.2).1)
      let x₀ : Fin n → ℂ := Pi.single i ((ζ₀ : ℂˣ) : ℂ) + Pi.single j 1
      have hgx₀ := hfix x₀ (by simp [x₀, hij.ne, hij.ne.symm])
      rcases hi_mem with hσi | hσi
      · have hσj : σ j = j := by
          by_contra hne; rcases eq_or_ne (σ j) i with hji | hji
          · exact hij.ne (σ.injective (hσi.trans hji.symm))
          · exact hne (σ.injective (hother (σ j) hji hne).1)
        have hσ : σ = 1 := Equiv.ext fun k ↦ by
          rcases eq_or_ne k i with rfl | hki; · exact hσi
          rcases eq_or_ne k j with rfl | hkj <;> [exact hσj; exact (hother k hki hkj).1]
        have hui : u i = 1 := Subtype.ext <| Units.ext <| mul_right_cancel₀ (ζ₀ : ℂˣ).ne_zero <| by
          simpa [ComplexReflectionGroup.monomialLinearEquiv_apply, hσ, x₀, hij.ne] using
            congrFun hgx₀ i
        have huj : u j = 1 := Subtype.ext <| Units.ext <| by
          simpa [ComplexReflectionGroup.monomialLinearEquiv_apply, hσ, x₀, hij.ne.symm] using
            congrFun hgx₀ j
        left; ext v k; rcases eq_or_ne k i with rfl | hki; · simp [hσ, hui]
        rcases eq_or_ne k j with rfl | hkj <;> [simp [hσ, huj]; simp [hσ, (hother k hki hkj).2]]
      · have hσj : σ j = i := by
          by_contra hne; rcases eq_or_ne (σ j) j with hjj | hjj
          · exact hij.ne (σ.injective (hσi.trans hjj.symm))
          · exact hjj (σ.injective (hother (σ j) hne hjj).1)
        have hσ : σ = Equiv.swap i j := Equiv.ext fun k ↦ by
          rcases eq_or_ne k i with rfl | hki; · simp [hσi]
          rcases eq_or_ne k j with rfl | hkj <;>
            [simp [hσj]; simp [(hother k hki hkj).1, Equiv.swap_apply_of_ne_of_ne hki hkj]]
        have hui : u i = ζ₀ := Subtype.ext <| Units.ext <| by
          simpa [ComplexReflectionGroup.monomialLinearEquiv_apply, hσ, Equiv.Perm.inv_def,
            Equiv.symm_swap, x₀, hij.ne, hij.ne.symm] using congrFun hgx₀ i
        have huj : u j = ζ₀⁻¹ := Subtype.ext <| eq_inv_of_mul_eq_one_left <| Units.ext <| by
          simpa [ComplexReflectionGroup.monomialLinearEquiv_apply, hσ, Equiv.Perm.inv_def,
            Equiv.symm_swap, x₀, hij.ne, hij.ne.symm] using congrFun hgx₀ j
        right; rw [← hui]
        exact monomialLinearEquiv_eq_grnSwapRefl u hij.ne hσ (by simp [hui, huj])
          fun k h1 h2 ↦ (hother k h1 h2).2
    · rcases h with rfl | rfl
      · exact ⟨(grnGroup n r).one_mem, fun _ _ ↦ rfl⟩
      · refine ⟨grnSwapRefl_mem_grnGroup i j ζ₀, fun x hx ↦ ?_⟩
        rw [mem_swapHyperplane_iff] at hx; ext k; rw [grnSwapRefl_apply_of_ne hij.ne]
        rcases eq_or_ne k i with rfl | hki; · simp [hx]
        rcases eq_or_ne k j with rfl | hkj <;> [simp [hx, hki]; simp [hki, hkj]]
  refine ⟨heq, ?_⟩
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq,
    show (swapHyperplaneStabilizer n r i j ((ζ₀ : ℂˣ) : ℂ) :
      Set ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) = {1, grnSwapRefl n r i j ζ₀} from heq]
  exact Set.ncard_pair (isReflection_grnSwapRefl hij.ne ζ₀).ne_one.symm

end HyperplanesAndStabilizers

section DiscriminantPolynomial

/-- The discriminant polynomial $\mathrm{disc}_{G(r, n)}(x) = \prod_{i=1}^n x_i^{r-1}
\prod_{1 \le i < j \le n} (x_i^r - x_j^r)$ of $G(r, n)$. -/
noncomputable def discGrn (n r : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  (∏ i : Fin n, MvPolynomial.X i ^ (r - 1)) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      (MvPolynomial.X p.1 ^ r - MvPolynomial.X p.2 ^ r)

theorem discGrn_def (n r : ℕ) (R : Type*) [CommRing R] :
    discGrn n r R =
      (∏ i : Fin n, MvPolynomial.X i ^ (r - 1)) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (MvPolynomial.X p.1 ^ r - MvPolynomial.X p.2 ^ r) := rfl
@[simp] theorem eval_discGrn {n r : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    MvPolynomial.eval x (discGrn n r R) =
      (∏ i : Fin n, x i ^ (r - 1)) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (x p.1 ^ r - x p.2 ^ r) := by simp [discGrn_def]
theorem discGrn_one (n : ℕ) (R : Type*) [CommRing R] :
    discGrn n 1 R =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) := by simp [discGrn_def]

/-- For $r \ge 1$ over any characteristic-zero integral domain $R$, `discGrn n r R` is nonzero. -/
theorem discGrn_ne_zero (n r : ℕ) (hr : 1 ≤ r) (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] : discGrn n r R ≠ 0 := by
  intro h0; let x : Fin n → R := fun i ↦ ((i.1 + 1 : ℕ) : R)
  have hev : MvPolynomial.eval x (discGrn n r R) = 0 := by rw [h0, map_zero]
  rw [eval_discGrn, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff] at hev
  rcases hev with ⟨i, _, hi⟩ | ⟨p, hp, hpeq⟩
  · exact pow_ne_zero (r - 1) (Nat.cast_ne_zero.mpr (by omega)) hi
  · rw [Finset.mem_filter] at hp
    have hcast : (((p.1.1 + 1) ^ r : ℕ) : R) ≠ (((p.2.1 + 1) ^ r : ℕ) : R) :=
      fun h ↦ (Nat.pow_lt_pow_left (by omega) (by omega)).ne (Nat.cast_injective h)
    push_cast at hcast; exact hcast (by simpa [x] using sub_eq_zero.mp hpeq)

/-- Over $\mathbb{C}$ for $r \ge 1$, $\prod_{\zeta \in \mu_r} (X_i - \zeta X_j) =
X_i^r - X_j^r$. -/
theorem prod_rootsOfUnity_X_sub_C_mul_X {n r : ℕ} (hr : 1 ≤ r)
    [Fintype (rootsOfUnity r ℂ)] (i j : Fin n) :
    ∏ ζ : rootsOfUnity r ℂ,
        (MvPolynomial.X i - MvPolynomial.C ((ζ : ℂˣ) : ℂ) * MvPolynomial.X j) =
      MvPolynomial.X i ^ r - MvPolynomial.X j ^ r := by
  have : NeZero r := ⟨by omega⟩
  have hpoly1 : (Polynomial.X ^ r - 1 : Polynomial ℂ) =
      ∏ ζ : rootsOfUnity r ℂ, (Polynomial.X - Polynomial.C ((ζ : ℂˣ) : ℂ)) := by
    rw [Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < r)
      (Complex.isPrimitiveRoot_exp r (by omega))]
    symm; refine Finset.prod_bij (fun ζ _ ↦ ((ζ : ℂˣ) : ℂ)) (fun ζ _ ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext (Units.ext h)) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < r), ← Units.val_pow_eq_pow_val,
        (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2, Units.val_one]
    · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < r)] at hμ
      exact ⟨(rootsOfUnityEquivNthRoots ℂ r).symm
        ⟨μ, (Polynomial.mem_nthRoots (by omega : 0 < r)).mpr hμ⟩, Finset.mem_univ _, rfl⟩
  have hcard : Fintype.card (rootsOfUnity r ℂ) = r := by
    rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity r]
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_prod, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
  by_cases hxj : x j = 0
  · simp [hxj, zero_pow (by omega : r ≠ 0), hcard]
  · have hev := congrArg (Polynomial.eval (x i / x j)) hpoly1
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    have hmul := congrArg (· * x j ^ r) hev
    have hpow : x j ^ r = ∏ _ζ : rootsOfUnity r ℂ, x j := by simp [Finset.prod_const, hcard]
    rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero r hxj), one_mul] at hmul
    conv_rhs at hmul => rw [hpow, ← Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl fun ζ _ ↦ ?_).trans hmul.symm
    rw [sub_mul, div_mul_cancel₀ _ hxj]

/-- Hyperplane-power factorization of $\mathrm{disc}_{G(r, n)}$: for $r \ge 1$,
$\mathrm{disc}_{G(r, n)}(x) = \prod_i x_i^{r-1} \prod_{i < j} \prod_{\zeta \in \mu_r}
(x_i - \zeta x_j)$. -/
theorem discGrn_eq_hyperplane_prod (n r : ℕ) (hr : 1 ≤ r) [Fintype (rootsOfUnity r ℂ)] :
    discGrn n r ℂ =
      (∏ i : Fin n, MvPolynomial.X i ^ (r - 1)) *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ∏ ζ : rootsOfUnity r ℂ,
            (MvPolynomial.X p.1 - MvPolynomial.C ((ζ : ℂˣ) : ℂ) * MvPolynomial.X p.2) := by
  rw [discGrn_def]; simp_rw [prod_rootsOfUnity_X_sub_C_mul_X hr]

/-- Every coordinate power $X_i^{r-1}$ divides `discGrn n r R`. -/
theorem X_pow_sub_one_dvd_discGrn {n r : ℕ} (R : Type*) [CommRing R] (i : Fin n) :
    MvPolynomial.X i ^ (r - 1) ∣ discGrn n r R :=
  dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
/-- For $i \neq j$, the difference $X_j^r - X_i^r$ divides `discGrn n r R`. -/
theorem X_pow_sub_X_pow_dvd_discGrn {n r : ℕ} (R : Type*) [CommRing R] {i j : Fin n}
    (hij : i ≠ j) : MvPolynomial.X j ^ r - MvPolynomial.X i ^ r ∣ discGrn n r R := by
  let f : Fin n × Fin n → MvPolynomial (Fin n) R :=
    fun p ↦ MvPolynomial.X p.1 ^ r - MvPolynomial.X p.2 ^ r
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by simp [hlt]
    have hdvd : f (i, j) ∣ discGrn n r R := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hmem) _
    rwa [← neg_dvd, neg_sub]
  · have hmem : (j, i) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by simp [hgt]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f hmem) _

/-- On the unramified domain $\Omega'$, the discriminant `discGrn n r ℂ` never vanishes. -/
theorem eval_discGrn_ne_zero_of_mem_distinctPowDomain {n r : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) : MvPolynomial.eval x (discGrn n r ℂ) ≠ 0 := by
  rw [eval_discGrn]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx.1 i))
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
  rw [Finset.mem_filter] at hp; exact sub_ne_zero.mpr (hx.2 p.1 p.2 hp.2.ne)
/-- For $r \ge 2$, `discGrn n r ℂ` is nonzero at $x \in \mathbb{C}^n$ if and only if
$x \in \Omega'$. -/
theorem eval_discGrn_ne_zero_iff {n r : ℕ} (hr : 2 ≤ r) {x : Fin n → ℂ} :
    MvPolynomial.eval x (discGrn n r ℂ) ≠ 0 ↔ x ∈ distinctPowDomain n r := by
  refine ⟨fun h ↦ ?_, eval_discGrn_ne_zero_of_mem_distinctPowDomain⟩
  rw [eval_discGrn, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  refine ⟨fun i hi0 ↦ ?_, fun i j hij hpow ↦ ?_⟩
  · have hi := h.1 i (Finset.mem_univ i); rw [hi0, zero_pow (by omega)] at hi; exact hi rfl
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h.2 (i, j) (by simp [hlt]) (sub_eq_zero.mpr hpow)
    · exact h.2 (j, i) (by simp [hgt]) (sub_eq_zero.mpr hpow.symm)
/-- At $r = 1$, `discGrn n 1 ℂ` is nonzero at $x \in \mathbb{C}^n$ if and only if $x$ has
pairwise distinct coordinates (`Function.Injective x`). -/
theorem eval_discGrn_one_ne_zero_iff {n : ℕ} {x : Fin n → ℂ} :
    MvPolynomial.eval x (discGrn n 1 ℂ) ≠ 0 ↔ Function.Injective x := by
  rw [discGrn_one, map_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj p hp ↦ ?_⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h (i, j) (by simp [hlt]) (by simp [hij])
    · exact h (j, i) (by simp [hgt]) (by simp [hij])
  · rw [Finset.mem_filter] at hp; simpa [sub_eq_zero] using fun h ↦ hp.2.ne (hinj h)

private lemma eval_discGrn_grn_eq_zero_iff {n r : ℕ} {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hg : g ∈ grnGroup n r) (x : Fin n → ℂ) :
    MvPolynomial.eval (g x) (discGrn n r ℂ) = 0 ↔ MvPolynomial.eval x (discGrn n r ℂ) = 0 := by
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  simp only [eval_discGrn, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Finset.mem_filter, ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow,
    show ∀ k, ((u k : ℂˣ) : ℂ) ^ r = 1 from fun k ↦ by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (u k : ℂˣ)).mp (u k).2, Units.val_one],
    one_mul, sub_eq_zero]
  refine or_congr ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi.resolve_left (pow_ne_zero _ (u i : ℂˣ).ne_zero)⟩,
      fun ⟨j, hj⟩ ↦ ⟨σ j, by simp [hj]⟩⟩
    ⟨fun ⟨p, hp, hpow⟩ ↦ ?_, fun ⟨p, hp, hpow⟩ ↦ ?_⟩
  · rcases lt_or_gt_of_ne (σ⁻¹.injective.ne hp.ne) with hlt | hgt
    · exact ⟨(σ⁻¹ p.1, σ⁻¹ p.2), hlt, hpow⟩
    · exact ⟨(σ⁻¹ p.2, σ⁻¹ p.1), hgt, hpow.symm⟩
  · rcases lt_or_gt_of_ne (σ.injective.ne hp.ne) with hlt | hgt
    · exact ⟨(σ p.1, σ p.2), hlt, by simpa using hpow⟩
    · exact ⟨(σ p.2, σ p.1), hgt, by simpa using hpow.symm⟩

/-- The zero locus $\{x \in \mathbb{C}^n \mid \mathrm{disc}_{G(r, n)}(x) = 0\}$ is stable
under $G(r, n)$. -/
theorem zeroLocus_discGrn_grnStable (n r : ℕ) :
    IsGrnStable {x | MvPolynomial.eval x (discGrn n r ℂ) = 0} r :=
  fun _ hg x hx ↦ (eval_discGrn_grn_eq_zero_iff hg x).mpr hx

end DiscriminantPolynomial

end Papers.arxiv_2608_18139
