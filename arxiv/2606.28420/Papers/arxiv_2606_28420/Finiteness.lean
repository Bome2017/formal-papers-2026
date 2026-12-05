module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2606_28420.StrongSemigroup
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Convex.Cone.Face.Exposed

/-!
# Finiteness of $\mathcal{ST}(E)$

Formalizes Section 5 of *A note on strong affine semigroups*
(`arXiv:2606.28420`): `numStrongSemigroup` ($L(m, g)$), primitive extremal ray generators
(`rayGen`), Proposition `\ref{EconAlgunRayoNoCompleto}` (`rayDeformSemigroup_mem_ST`), cone
zonotope $\mathcal{A}$ (`coneZonotope`), supporting forms (`SupportingRayProjection`,
`upsilonProj`, `specialLineSubmonoid`), Proposition `\ref{AconLineaMinimal}`
(`prop_lineDeformSemigroup`, with repaired genus $\mathrm{g}(T) = \tilde{g} + 1 +
\mathrm{g}(R(E))$), and `tfae_finite_semigroups_of_multSet`.

## Source correspondence

- `Strong_arXiv.tex`, Section 5, lines 335–434, and Section 3
  (`eq. \ref{coneHyperplanes}`), lines 123–128.

## Formalization Notes

- Proposition `\ref{AconLineaMinimal}` (`Strong_arXiv.tex`, lines 380–386): removing the
  $\tilde{g} + 1$ distinct elements $\{a, a + n, \ldots, a + \tilde{g} n\} \subseteq R(E)$ yields
  $\mathrm{g}(T) = \tilde{g} + 1 + \mathrm{g}(R(E))$, rather than $\tilde{g} + \mathrm{g}(R(E))$.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

private lemma nsmul_right_injective {p : ℕ} {n : Fin p → ℕ} (hn : n ≠ 0) :
    Injective (fun k : ℕ ↦ k • n) := fun _ _ h ↦ Nat.mul_right_cancel
  (coordSum_pos_iff.mpr hn) (by simpa only [coordSum_nsmul] using congrArg coordSum h)

private lemma nsmul_ne_zero_of_ne_zero {p : ℕ} {k : ℕ} (hk : k ≠ 0) {n : Fin p → ℕ}
    (hn : n ≠ 0) : k • n ≠ 0 := fun h ↦
  Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hk) (coordSum_pos_iff.mpr hn))
    (by simpa only [coordSum_nsmul, coordSum_zero] using congrArg coordSum h)

private lemma bigSemigroup_add_intCone {p : ℕ} {E : Set (Fin p → ℕ)} {x c : Fin p → ℕ}
    (hx : x ∈ bigSemigroup E) (hx0 : x ≠ 0) (hc : c ∈ intCone E) : x + c ∈ bigSemigroup E := by
  rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e, he, d, hd, rfl⟩
  · exact (hx0 rfl).elim
  · exact mem_bigSemigroup_iff.mpr (Or.inr ⟨e, he, d + c, (intCone E).add_mem hd hc,
      add_assoc e d c⟩)

private lemma multSet_eq_of_subset_le_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)}
    (hE : IsIncomparable E) {T : AddSubmonoid (Fin p → ℕ)}
    (hE_sub : E ⊆ (T : Set (Fin p → ℕ))) (hT_le : T ≤ bigSemigroup E) :
    intCone (T : Set (Fin p → ℕ)) = intCone E ∧ multSet T = E := by
  have hint : intCone (T : Set (Fin p → ℕ)) = intCone E := le_antisymm
    (intCone_bigSemigroup (E := E) ▸ intCone_mono (SetLike.coe_subset_coe.mpr hT_le))
    (intCone_mono hE_sub)
  refine ⟨hint, Set.ext fun x ↦ ?_⟩; rw [mem_multSet_iff, hint]
  refine ⟨fun ⟨hxT, hx0, hmin⟩ ↦ ?_, fun hxE ↦
    ⟨hE_sub hxE, (isIncomparable_iff.mp hE).2.1 x hxE, fun y hyT hy0 hyx ↦ ?_⟩⟩
  · obtain ⟨e, heE, hex⟩ := exists_mult_le_of_mem (hT_le hxT) hx0
    rw [multSet_bigSemigroup hE] at heE; rw [intCone_bigSemigroup] at hex
    exact (hmin e (hE_sub heE) ((isIncomparable_iff.mp hE).2.1 e heE) hex) ▸ heE
  · obtain ⟨e, heE, hey⟩ := exists_mult_le_of_mem (hT_le hyT) hy0
    rw [multSet_bigSemigroup hE] at heE; rw [intCone_bigSemigroup] at hey
    have := (isIncomparable_iff.mp hE).2.2 e heE x hxE (leMonoid_trans hey hyx)
    subst this; exact leMonoid_antisymm hyx hey

/-! ### Strong Numerical Semigroups $L(m, g)$ -/

section NumericalStrong

/-- The strong numerical semigroup $L(m, g)$ (`Strong_arXiv.tex`, eq. `NumericalStrong`). -/
def numStrongSemigroup (m g : ℕ) : AddSubmonoid ℕ where
  carrier := {k : ℕ | (∃ j ≤ g / (m - 1), k = j * m) ∨ g / (m - 1) * m + g % (m - 1) + 1 ≤ k}
  zero_mem' := Or.inl ⟨0, Nat.zero_le _, (Nat.zero_mul m).symm⟩
  add_mem' := by
    intro x y hx hy; by_cases hm : 2 ≤ m
    · have hmod := Nat.mod_lt g (by omega : 0 < m - 1)
      rcases hx with ⟨j₁, hj₁, rfl⟩ | _ <;> rcases hy with ⟨j₂, hj₂, rfl⟩ | _
      · by_cases hsum : j₁ + j₂ ≤ g / (m - 1)
        · exact Or.inl ⟨j₁ + j₂, hsum, (Nat.add_mul j₁ j₂ m).symm⟩
        · have hmul := Nat.mul_le_mul_right m (by omega : g / (m - 1) + 1 ≤ j₁ + j₂)
          rw [Nat.add_mul, Nat.one_mul] at hmul; rw [← Nat.add_mul]; exact Or.inr (by omega)
      all_goals exact Or.inr (by omega)
    · have hdiv0 : g / (m - 1) = 0 := by rw [show m - 1 = 0 by omega, Nat.div_zero]
      rcases hx with ⟨j₁, hj₁, rfl⟩ | _
      · rw [hdiv0] at hj₁; simpa [Nat.eq_zero_of_le_zero hj₁] using hy
      · exact Or.inr (by omega)

theorem numStrongSemigroup_def (m g : ℕ) : (numStrongSemigroup m g : Set ℕ) =
    {k : ℕ | (∃ j ≤ g / (m - 1), k = j * m) ∨ g / (m - 1) * m + g % (m - 1) + 1 ≤ k} := by
  rw [numStrongSemigroup]; rfl

lemma mem_numStrongSemigroup_iff {m g k : ℕ} : k ∈ numStrongSemigroup m g ↔
    (∃ j ≤ g / (m - 1), k = j * m) ∨ g / (m - 1) * m + g % (m - 1) + 1 ≤ k := by
  rw [← SetLike.mem_coe, numStrongSemigroup_def, Set.mem_ofPred_eq]

theorem numStrongSemigroup_min_nonzero {m g : ℕ} (hm : 2 ≤ m) (hg : m - 1 ≤ g) :
    m ∈ numStrongSemigroup m g ∧ ∀ k ∈ numStrongSemigroup m g, k ≠ 0 → m ≤ k := by
  have hq : 1 ≤ g / (m - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hg)
  refine ⟨mem_numStrongSemigroup_iff.mpr (Or.inl ⟨1, hq, (one_mul m).symm⟩), fun k hk hk0 ↦ ?_⟩
  rcases mem_numStrongSemigroup_iff.mp hk with ⟨j, _, rfl⟩ | _
  · exact Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero fun hj ↦ hk0 (by simp [hj]))
  · have := Nat.le_mul_of_pos_left m hq; omega

theorem finite_univ_sdiff_numStrongSemigroup (m g : ℕ) :
    (Set.univ \ (numStrongSemigroup m g : Set ℕ)).Finite :=
  (Finset.range (g / (m - 1) * m + g % (m - 1) + 1)).finite_toSet.subset fun _ hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra
    exact hk.2 (mem_numStrongSemigroup_iff.mpr (Or.inr (by omega)))

theorem numStrongSemigroup_gaps_ncard {m g : ℕ} (hm : 2 ≤ m) :
    (Set.univ \ (numStrongSemigroup m g : Set ℕ)).ncard = g := by
  let q := g / (m - 1); let c := q * m + g % (m - 1) + 1
  let mults : Finset ℕ := (Finset.range (q + 1)).image (· * m)
  have hsub : mults ⊆ Finset.range c := fun _ hk ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk; rw [Finset.mem_range] at hj ⊢
    have := Nat.mul_le_mul_right m (by omega : j ≤ q); omega
  have hset : Set.univ \ (numStrongSemigroup m g : Set ℕ) =
      ((Finset.range c \ mults : Finset ℕ) : Set ℕ) := by
    ext k; simp only [Set.mem_sdiff, Set.mem_univ, true_and, SetLike.mem_coe,
      mem_numStrongSemigroup_iff, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, mults, q,
      c]; push Not
    exact ⟨fun h ↦ ⟨h.2, fun j hj hjm ↦ h.1 j (by omega) hjm.symm⟩,
      fun ⟨hkc, hnot⟩ ↦ ⟨fun j hj heq ↦ hnot j (by omega) heq.symm, hkc⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub, Finset.card_range,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h),
    Finset.card_range]
  have hqm : q * m = q * (m - 1) + q := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  have := Nat.div_add_mod' g (m - 1); dsimp only [c, q] at *; omega

theorem numStrongSemigroup_isStrong {m g : ℕ} (hm : 2 ≤ m) (hg : m - 1 ≤ g) :
    ∀ x ∈ numStrongSemigroup m g, x ≠ 0 → ∀ y ∈ numStrongSemigroup m g, y ≠ 0 → x ≠ y →
      m ≤ x + y ∧ x + y - m ∈ numStrongSemigroup m g := by
  have hq : 1 ≤ g / (m - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hg)
  have hmod := Nat.mod_lt g (by omega : 0 < m - 1)
  have hmin := numStrongSemigroup_min_nonzero hm hg
  intro x hx hx0 y hy hy0 _; have hmx := hmin.2 x hx hx0; have hmy := hmin.2 y hy hy0
  refine ⟨by omega, ?_⟩; rw [mem_numStrongSemigroup_iff]
  rcases mem_numStrongSemigroup_iff.mp hx with ⟨j₁, _, rfl⟩ | _ <;>
    rcases mem_numStrongSemigroup_iff.mp hy with ⟨j₂, _, rfl⟩ | _
  · have hj1 : 1 ≤ j₁ := Nat.pos_of_ne_zero fun h ↦ hx0 (by simp [h])
    have hj2 : 1 ≤ j₂ := Nat.pos_of_ne_zero fun h ↦ hy0 (by simp [h])
    have heq : j₁ * m + j₂ * m - m = (j₁ + j₂ - 1) * m := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.add_mul]
    by_cases hle : j₁ + j₂ - 1 ≤ g / (m - 1)
    · exact Or.inl ⟨j₁ + j₂ - 1, hle, heq⟩
    · have hmul := Nat.mul_le_mul_right m (by omega : g / (m - 1) + 1 ≤ j₁ + j₂ - 1)
      rw [Nat.add_mul, Nat.one_mul] at hmul; exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · have := Nat.le_mul_of_pos_left m hq; exact Or.inr (by omega)

theorem isNumericalSemigroup_numStrongSemigroup (m g : ℕ) :
    (numStrongSemigroup m g).IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_def, Set.compl_eq_univ_sdiff]
  exact finite_univ_sdiff_numStrongSemigroup m g

theorem numericalGenus_numStrongSemigroup {m g : ℕ} (hm : 2 ≤ m) :
    (numStrongSemigroup m g).numericalGenus = g := by
  rw [AddSubmonoid.numericalGenus_def]
  have hgaps : (numStrongSemigroup m g).numericalGaps =
      Set.univ \ (numStrongSemigroup m g : Set ℕ) := by
    ext n
    simp [AddSubmonoid.mem_numericalGaps]
  rw [hgaps]
  exact numStrongSemigroup_gaps_ncard hm

theorem numericalMultiplicity_numStrongSemigroup {m g : ℕ} (hm : 2 ≤ m) (hg : m - 1 ≤ g) :
    (numStrongSemigroup m g).numericalMultiplicity = m := by
  have hmin := numStrongSemigroup_min_nonzero hm hg
  exact le_antisymm (AddSubmonoid.numericalMultiplicity_le hmin.1 (by omega))
    (hmin.2 _ (AddSubmonoid.numericalMultiplicity_mem (isNumericalSemigroup_numStrongSemigroup m g))
      (AddSubmonoid.numericalMultiplicity_pos (isNumericalSemigroup_numStrongSemigroup m g)).ne')

end NumericalStrong

/-! ### Extremal Rays and Primitive Lattice Generators -/

section ExtremalRays

/-- The set of extremal rays of `ratCone E`. -/
noncomputable def extremalRays {p : ℕ} (E : Set (Fin p → ℕ)) :
    Set (PointedCone ℚ (Fin p → ℚ)) := {τ | (ratCone E).IsExtremalRay τ}

theorem extremalRays_def {p : ℕ} (E : Set (Fin p → ℕ)) :
    extremalRays E = {τ | (ratCone E).IsExtremalRay τ} := by rw [extremalRays]

lemma mem_extremalRays_iff {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)} :
    τ ∈ extremalRays E ↔ (ratCone E).IsExtremalRay τ := by rw [extremalRays_def, Set.mem_ofPred_eq]

/-- Predicate asserting that `n ≠ 0` is the primitive $\mathbb{N}^p$-generator of the ray `τ`. -/
def IsPrimitiveRayGen {p : ℕ} (τ : PointedCone ℚ (Fin p → ℚ)) (n : Fin p → ℕ) : Prop :=
  n ≠ 0 ∧ ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n

theorem isPrimitiveRayGen_def {p : ℕ} (τ : PointedCone ℚ (Fin p → ℚ)) (n : Fin p → ℕ) :
    IsPrimitiveRayGen τ n = (n ≠ 0 ∧ ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n) := by
  rw [IsPrimitiveRayGen]

lemma isPrimitiveRayGen_iff {p : ℕ} {τ : PointedCone ℚ (Fin p → ℚ)} {n : Fin p → ℕ} :
    IsPrimitiveRayGen τ n ↔ n ≠ 0 ∧ ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n := by
  rw [isPrimitiveRayGen_def]

theorem isPrimitiveRayGen_unique {p : ℕ} {τ : PointedCone ℚ (Fin p → ℚ)} {n₁ n₂ : Fin p → ℕ}
    (h₁ : IsPrimitiveRayGen τ n₁) (h₂ : IsPrimitiveRayGen τ n₂) : n₁ = n₂ := by
  rw [isPrimitiveRayGen_iff] at h₁ h₂
  obtain ⟨k₁, hk₁⟩ := (h₂.2 n₁).mp ((h₁.2 n₁).mpr ⟨1, (one_smul ℕ n₁).symm⟩)
  obtain ⟨k₂, hk₂⟩ := (h₁.2 n₂).mp ((h₂.2 n₂).mpr ⟨1, (one_smul ℕ n₂).symm⟩)
  have hsum := congrArg coordSum (show (1 : ℕ) • n₁ = (k₁ * k₂) • n₁ by
    rw [one_smul, mul_comm, mul_nsmul, ← hk₂, ← hk₁])
  simp only [one_smul, coordSum_nsmul] at hsum
  have hk12 : k₁ * k₂ = 1 :=
    (Nat.mul_right_cancel (coordSum_pos_iff.mpr h₁.1) (by simpa [one_mul] using hsum)).symm
  rw [(mul_eq_one.mp hk12).1, one_smul] at hk₁; exact hk₁

theorem exists_mem_E_ray {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    ∃ e ∈ E, e ≠ 0 ∧ τ = (ℚ ∙₊ natToRat p e) := by
  obtain ⟨v, rfl, hv⟩ := hτ
  obtain ⟨c, hcsupp, hcsum⟩ := Submodule.mem_span_set.mp (ratCone_def E ▸ hv.mem)
  have hex : ∃ u ∈ c.support, u ≠ 0 ∧ (c u : ℚ) ≠ 0 := by
    by_contra hno; push Not at hno
    refine hv.ne_zero (hcsum.symm.trans (Finset.sum_eq_zero fun u hu ↦ ?_))
    dsimp only; by_cases hu0 : u = 0; · simp [hu0]
    · rw [← Nonneg.coe_smul, hno u hu hu0, zero_smul]
  obtain ⟨u, hu_supp, hu0, hcu⟩ := hex; obtain ⟨e, heE, rfl⟩ := hcsupp hu_supp
  have hsum_eq : (c (natToRat p e) : ℚ) • natToRat p e +
      ∑ w ∈ c.support.erase (natToRat p e), (c w : ℚ) • w = v := by
    rw [← hcsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hu_supp]; rfl
  have hrest : (∑ w ∈ c.support.erase (natToRat p e), (c w : ℚ) • w) ∈ ratCone E :=
    (ratCone E).sum_mem fun w hw ↦ ratCone_def E ▸ (PointedCone.hull ℚ _).smul_mem (c w).2
      (PointedCone.subset_hull (hcsupp (Finset.mem_of_mem_erase hw)))
  obtain ⟨q, hq0, hqe⟩ := PointedCone.mem_hull_singleton.mp (hv.isFaceOf.mem_of_smul_add_mem
    (subset_ratCone_image E ⟨e, heE, rfl⟩) hrest
    (lt_of_le_of_ne (c (natToRat p e)).2 (Ne.symm hcu)) (hsum_eq ▸ PointedCone.subset_hull rfl))
  exact ⟨e, heE, fun h0 ↦ hu0 (by rw [h0, map_zero]),
    by rw [← hqe, PointedCone.hull_singleton_smul_of_pos
      (lt_of_le_of_ne hq0 fun h0 ↦ hu0 (by simpa [← h0] using hqe.symm))]⟩

theorem exists_primitive_rayGen {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    ∃ n : Fin p → ℕ, n ≠ 0 ∧ ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n := by
  obtain ⟨x₀, _, hx₀0, hτ_eq⟩ := exists_mem_E_ray hτ
  let d : ℕ := Finset.univ.gcd x₀
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hx₀0 (funext fun i ↦
    (Finset.gcd_eq_zero_iff.mp hd0) i (Finset.mem_univ i))
  let n : Fin p → ℕ := fun i ↦ x₀ i / d
  have hdn : d • n = x₀ := funext fun i ↦ Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hτ_n : τ = (ℚ ∙₊ natToRat p n) := by
    rw [hτ_eq, ← hdn, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    exact PointedCone.hull_singleton_smul_of_pos (Nat.cast_pos.mpr hd_pos) _
  refine ⟨n, fun hn ↦ hx₀0 (by rw [← hdn, hn, smul_zero]), fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨q, hq0, hqx⟩ := PointedCone.mem_hull_singleton.mp (hτ_n ▸ hx)
    let k := q.num.toNat; let b := q.den
    have hk_eq : (k : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    have hcop : k.Coprime b := (show k = q.num.natAbs by simpa using congrArg Int.natAbs hk_eq) ▸
      q.reduced
    have hbq : (b : ℚ) * q = (k : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]; exact_mod_cast hk_eq.symm
    have hmul : ∀ i : Fin p, b * x i = k * n i := fun i ↦ Nat.cast_injective (R := ℚ) (by
      have hi := congrFun hqx i; simp only [Pi.smul_apply, smul_eq_mul, natToRat_apply] at hi
      push_cast; rw [← hi, ← mul_assoc, hbq])
    have hb1 : b = 1 := Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hd_pos).mp (by
      simpa using Finset.dvd_gcd fun i _ ↦ hdn ▸ Nat.mul_dvd_mul_left d
        (hcop.symm.dvd_of_dvd_mul_left ⟨x i, (hmul i).symm⟩)))
    exact ⟨k, funext fun i ↦ by simpa [hb1] using hmul i⟩
  · rintro ⟨k, rfl⟩; rw [hτ_n, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    exact PointedCone.mem_hull_singleton.mpr ⟨k, Nat.cast_nonneg k, rfl⟩

/-- Canonical primitive lattice generator `n_τ ∈ ℕ^p \ {0}` of an extremal ray `τ`. -/
noncomputable def rayGen {p : ℕ} (E : Set (Fin p → ℕ)) (τ : PointedCone ℚ (Fin p → ℚ)) :
    Fin p → ℕ := by
  classical
  exact if h : (ratCone E).IsExtremalRay τ then Classical.choose (exists_primitive_rayGen h) else 0

theorem rayGen_def {p : ℕ} (E : Set (Fin p → ℕ)) (τ : PointedCone ℚ (Fin p → ℚ)) :
    rayGen E τ = (by
      classical
      exact if h : (ratCone E).IsExtremalRay τ then
        Classical.choose (exists_primitive_rayGen h) else 0) := by rw [rayGen]

theorem isPrimitiveRayGen_rayGen {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    IsPrimitiveRayGen τ (rayGen E τ) := by
  classical
  rw [rayGen_def, dite_eq_left hτ]
  exact isPrimitiveRayGen_iff.mpr (Classical.choose_spec (exists_primitive_rayGen hτ))

theorem rayGen_ne_zero {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) : rayGen E τ ≠ 0 := (isPrimitiveRayGen_rayGen hτ).1

theorem mem_ray_iff_exists_nsmul {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) (x : Fin p → ℕ) :
    natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • rayGen E τ := (isPrimitiveRayGen_rayGen hτ).2 x

theorem eq_hull_natToRat_rayGen {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    τ = (ℚ ∙₊ natToRat p (rayGen E τ)) := by
  obtain ⟨x₀, _, hx₀0, hτ_eq⟩ := exists_mem_E_ray hτ
  obtain ⟨k, hk⟩ := (mem_ray_iff_exists_nsmul hτ x₀).mp (hτ_eq ▸ PointedCone.subset_hull rfl)
  have hkq : (0 : ℚ) < (k : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ hx₀0 (by simp [hk, h]))
  conv_lhs => rw [hτ_eq, hk, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
  exact PointedCone.hull_singleton_smul_of_pos hkq (natToRat p (rayGen E τ))

theorem rayGen_mem_intCone {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    rayGen E τ ∈ intCone E :=
  mem_intCone_iff_mem_ratCone.mpr
    (hτ.isFaceOf.le ((mem_ray_iff_exists_nsmul hτ _).mpr ⟨1, (one_smul ℕ _).symm⟩))

theorem finite_extremalRays {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    (extremalRays E).Finite :=
  (hE.image (fun e : Fin p → ℕ ↦ (ℚ ∙₊ natToRat p e))).subset fun _ hτ ↦
    let ⟨e, heE, _, heq⟩ := exists_mem_E_ray (mem_extremalRays_iff.mp hτ); ⟨e, heE, heq.symm⟩

theorem exists_extremalRay_coeffs {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {z : Fin p → ℕ} (hz : z ∈ intCone E) :
    ∃ β : PointedCone ℚ (Fin p → ℚ) → ℚ, (∀ τ ∈ extremalRays E, 0 ≤ β τ) ∧
      natToRat p z =
        ∑ τ ∈ (finite_extremalRays hE).toFinset, β τ • natToRat p (rayGen E τ) := by
  classical
  obtain ⟨s, hs_ext, hC_eq⟩ :=
    PointedCone.FG.eq_hull_extremalRayGens (ratCone_fg hE) (ratCone_salient E)
  obtain ⟨c, hcsupp, hcsum⟩ :=
    Submodule.mem_span_set.mp (hC_eq ▸ mem_intCone_iff_mem_ratCone.mp hz)
  have hq : ∀ v ∈ s, ∃ q : ℚ, 0 ≤ q ∧ q • natToRat p (rayGen E (ℚ ∙₊ v)) = v := fun v hv ↦
    PointedCone.mem_hull_singleton.mp ((eq_hull_natToRat_rayGen
      (hs_ext v hv).isExtremalRay) ▸ (PointedCone.subset_hull rfl : v ∈ (ℚ ∙₊ v)))
  choose! q hq0 hqv using hq
  let Ωfin := (finite_extremalRays hE).toFinset
  let β : PointedCone ℚ (Fin p → ℚ) → ℚ := fun τ ↦
    ∑ v ∈ s, if (ℚ ∙₊ v) = τ then (c v : ℚ) * q v else 0
  refine ⟨β, fun τ _ ↦ Finset.sum_nonneg fun v _ ↦ by
    split_ifs <;> [exact mul_nonneg (c v).2 (hq0 v (by assumption)); exact le_rfl], ?_⟩
  have hsum_s : (∑ v ∈ s, (c v : ℚ) • v) = natToRat p z := by
    rw [← hcsum, Finsupp.sum]
    exact (Finset.sum_subset (fun v hv ↦ hcsupp hv) fun v _ hv0 ↦ by
      simp [Finsupp.notMem_support_iff.mp hv0]).symm
  rw [← hsum_s, show (∑ τ ∈ Ωfin, β τ • natToRat p (rayGen E τ)) = ∑ v ∈ s, ∑ τ ∈ Ωfin,
      (if (ℚ ∙₊ v) = τ then (c v : ℚ) * q v else 0) • natToRat p (rayGen E τ) by
    simp only [β, Finset.sum_smul]; exact Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_eq_single (ℚ ∙₊ v) (fun τ _ hne ↦ by simp [hne.symm])
    (fun hnot ↦ (hnot ((Set.Finite.mem_toFinset _).mpr
      (mem_extremalRays_iff.mpr (hs_ext v hv).isExtremalRay))).elim)]
  simp only [↓reduceIte, mul_smul, hqv v hv, Nonneg.coe_smul]

end ExtremalRays

private lemma ray_mem_intCone {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    n ∈ intCone E :=
  mem_intCone_iff_mem_ratCone.mpr (hτ.isFaceOf.le ((hn.2 n).mpr ⟨1, (one_smul ℕ n).symm⟩))

private lemma csemigroup_mult_of_le_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)}
    (hE : IsIncomparable E) {T : AddSubmonoid (Fin p → ℕ)} (hT_le : T ≤ bigSemigroup E)
    (hE_sub : E ⊆ (T : Set (Fin p → ℕ))) (hfin_gaps : (gaps T).Finite) :
    intCone (T : Set (Fin p → ℕ)) = intCone E ∧ multSet T = E ∧ IsCSemigroup T := by
  obtain ⟨hint, hmult⟩ := multSet_eq_of_subset_le_bigSemigroup hE hE_sub hT_le
  have hfg := fg_of_le_of_finite_sdiff hT_le (fg_bigSemigroup (isIncomparable_iff.mp hE).1)
    (hfin_gaps.subset fun _ ⟨hxR, hxT⟩ ↦
      mem_gaps_iff.mpr ⟨hint ▸ bigSemigroup_le_intCone E hxR, hxT⟩)
  exact ⟨hint, hmult, isCSemigroup_iff.mpr ⟨hfg, hfin_gaps⟩⟩

private lemma add_ne_of_mem_E {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {x y e : Fin p → ℕ} (hx : x ∈ bigSemigroup E) (hx0 : x ≠ 0)
    (hy : y ∈ bigSemigroup E) (hy0 : y ≠ 0) (he : e ∈ E) : x + y ≠ e := fun hxy ↦ by
  rcases mem_bigSemigroup_iff.mp hx with rfl | ⟨e₁, he₁, d₁, hd₁, rfl⟩
  · exact hx0 rfl
  · have := (isIncomparable_iff.mp hE).2.2 e₁ he₁ e he (leMonoid_iff.mpr
      ⟨d₁ + y, (intCone E).add_mem hd₁ (bigSemigroup_le_intCone E hy), by rw [← add_assoc, hxy]⟩)
    subst this
    exact hy0 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun (add_left_cancel
      (by rw [← add_assoc, hxy, add_zero] : e₁ + (d₁ + y) = e₁ + 0)) i)).2)

/-! ### Proposition `\ref{EconAlgunRayoNoCompleto}`: Incomplete Extremal Rays -/

section IncompleteRay

/-- The deformed submonoid $T = (R(E) \setminus \tau) \sqcup L_\tau(L(m, \tilde{g}))$. -/
noncomputable def rayDeformSemigroup {p : ℕ} (E : Set (Fin p → ℕ))
    (τ : PointedCone ℚ (Fin p → ℚ)) (n : Fin p → ℕ) (m gtilde : ℕ)
    (hτ : (ratCone E).IsExtremalRay τ) (hn : IsPrimitiveRayGen τ n)
    (hm : 2 ≤ m) (hmn : m • n ∈ bigSemigroup E) (hg : m - 1 ≤ gtilde) :
    AddSubmonoid (Fin p → ℕ) where
  carrier := {x | (x ∈ bigSemigroup E ∧ natToRat p x ∉ τ) ∨
    (∃ k ∈ numStrongSemigroup m gtilde, x = k • n)}
  zero_mem' := Or.inr ⟨0, (numStrongSemigroup m gtilde).zero_mem, (zero_smul ℕ n).symm⟩
  add_mem' := by
    have hbig : ∀ z, ((z ∈ bigSemigroup E ∧ natToRat p z ∉ τ) ∨
        (∃ k ∈ numStrongSemigroup m gtilde, z = k • n)) → z ∈ bigSemigroup E := by
      rintro z (⟨hz, _⟩ | ⟨k, hk, rfl⟩); · exact hz
      by_cases hk0 : k = 0; · subst hk0; simp
      rw [← Nat.add_sub_of_le ((numStrongSemigroup_min_nonzero hm hg).2 k hk hk0), add_nsmul]
      exact bigSemigroup_add_intCone hmn (nsmul_ne_zero_of_ne_zero (by omega) hn.1)
        ((intCone E).nsmul_mem (ray_mem_intCone hτ hn) _)
    intro x y hx hy
    by_cases hxyτ : natToRat p (x + y) ∈ τ
    · have hxr := mem_intCone_iff_mem_ratCone.mp (bigSemigroup_le_intCone E (hbig x hx))
      have hyr := mem_intCone_iff_mem_ratCone.mp (bigSemigroup_le_intCone E (hbig y hy))
      rw [map_add] at hxyτ
      rcases hx with ⟨_, hnot⟩ | ⟨k₁, hk₁, rfl⟩
      · exact (hnot (hτ.isFaceOf.mem_of_add_mem_left hxr hyr hxyτ)).elim
      rcases hy with ⟨_, hnot⟩ | ⟨k₂, hk₂, rfl⟩
      · exact (hnot (hτ.isFaceOf.mem_of_add_mem_right hxr hyr hxyτ)).elim
      exact Or.inr ⟨k₁ + k₂, (numStrongSemigroup m gtilde).add_mem hk₁ hk₂, by rw [add_nsmul]⟩
    · exact Or.inl ⟨(bigSemigroup E).add_mem (hbig x hx) (hbig y hy), hxyτ⟩

theorem rayDeformSemigroup_def {p : ℕ} (E : Set (Fin p → ℕ)) (τ : PointedCone ℚ (Fin p → ℚ))
    (n : Fin p → ℕ) (m gtilde : ℕ) (hτ : (ratCone E).IsExtremalRay τ) (hn : IsPrimitiveRayGen τ n)
    (hm : 2 ≤ m) (hmn : m • n ∈ bigSemigroup E) (hg : m - 1 ≤ gtilde) :
    (rayDeformSemigroup E τ n m gtilde hτ hn hm hmn hg : Set (Fin p → ℕ)) =
      {x | (x ∈ bigSemigroup E ∧ natToRat p x ∉ τ) ∨
        (∃ k ∈ numStrongSemigroup m gtilde, x = k • n)} := by rw [rayDeformSemigroup]; rfl

lemma mem_rayDeformSemigroup_iff {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    {n : Fin p → ℕ} {m gtilde : ℕ} {hτ : (ratCone E).IsExtremalRay τ} {hn : IsPrimitiveRayGen τ n}
    {hm : 2 ≤ m} {hmn : m • n ∈ bigSemigroup E} {hg : m - 1 ≤ gtilde} {x : Fin p → ℕ} :
    x ∈ rayDeformSemigroup E τ n m gtilde hτ hn hm hmn hg ↔
      (x ∈ bigSemigroup E ∧ natToRat p x ∉ τ) ∨
        (∃ k ∈ numStrongSemigroup m gtilde, x = k • n) := by
  rw [← SetLike.mem_coe, rayDeformSemigroup_def, Set.mem_ofPred_eq]

theorem exists_pos_nsmul_mem_bigSemigroup_ray {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k • n ∈ bigSemigroup E := by
  obtain ⟨e, heE, he0, hτ_eq⟩ := exists_mem_E_ray hτ
  obtain ⟨k, hk⟩ := (hn.2 e).mp (hτ_eq ▸ PointedCone.subset_hull rfl)
  exact ⟨k, Nat.pos_of_ne_zero fun hk0 ↦ he0 (by simp [hk, hk0]),
    hk ▸ closure_le_bigSemigroup E (AddSubmonoid.subset_closure heE)⟩

/-- Least positive multiple `m = min { k ≥ 1 | k • n ∈ R(E) }` along extremal ray `τ`. -/
noncomputable def minRayMult {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) : ℕ :=
  @Nat.find (fun k ↦ 1 ≤ k ∧ k • n ∈ bigSemigroup E) (Classical.decPred _)
    (exists_pos_nsmul_mem_bigSemigroup_ray hτ hn)

theorem minRayMult_def {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    minRayMult hτ hn = @Nat.find (fun k ↦ 1 ≤ k ∧ k • n ∈ bigSemigroup E) (Classical.decPred _)
      (exists_pos_nsmul_mem_bigSemigroup_ray hτ hn) := by rw [minRayMult]

theorem one_le_minRayMult {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    1 ≤ minRayMult hτ hn := by
  rw [minRayMult_def]
  exact (@Nat.find_spec (fun k ↦ 1 ≤ k ∧ k • n ∈ bigSemigroup E) (Classical.decPred _) _).1

theorem minRayMult_nsmul_mem {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    minRayMult hτ hn • n ∈ bigSemigroup E := by
  rw [minRayMult_def]
  exact (@Nat.find_spec (fun k ↦ 1 ≤ k ∧ k • n ∈ bigSemigroup E) (Classical.decPred _) _).2

theorem minRayMult_le {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (hτ : (ratCone E).IsExtremalRay τ) {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k • n ∈ bigSemigroup E) : minRayMult hτ hn ≤ k := by
  rw [minRayMult_def]
  exact @Nat.find_min' (fun k ↦ 1 ≤ k ∧ k • n ∈ bigSemigroup E) (Classical.decPred _) _ _ ⟨hk1, hk⟩

theorem minRayMult_nsmul_mem_E {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) : minRayMult hτ hn • n ∈ E := by
  have hm0 := nsmul_ne_zero_of_ne_zero (Nat.ne_of_gt (one_le_minRayMult hτ hn)) hn.1
  rcases mem_bigSemigroup_iff.mp (minRayMult_nsmul_mem hτ hn) with h0 | ⟨e, heE, c, hc, hec⟩
  · exact (hm0 h0).elim
  · have hsum_rat : natToRat p e + natToRat p c ∈ τ := by
      rw [← map_add, ← hec]; exact (hn.2 _).mpr ⟨minRayMult hτ hn, rfl⟩
    have her := mem_intCone_iff_mem_ratCone.mp (subset_intCone heE)
    have hcr := mem_intCone_iff_mem_ratCone.mp hc
    obtain ⟨k₁, hk₁⟩ := (hn.2 e).mp (hτ.isFaceOf.mem_of_add_mem_left her hcr hsum_rat)
    obtain ⟨k₂, hk₂⟩ := (hn.2 c).mp (hτ.isFaceOf.mem_of_add_mem_right her hcr hsum_rat)
    have hk₁1 : 1 ≤ k₁ := Nat.pos_of_ne_zero fun h ↦
      (isIncomparable_iff.mp hE).2.1 e heE (by simp [hk₁, h])
    have hm_le := minRayMult_le hτ hn hk₁1
      (hk₁ ▸ closure_le_bigSemigroup E (AddSubmonoid.subset_closure heE))
    have hm_eq : minRayMult hτ hn = k₁ + k₂ := Nat.mul_right_cancel (coordSum_pos_iff.mpr hn.1)
      (by have hcs := congrArg coordSum hec
          rw [hk₁, hk₂, coordSum_add, coordSum_nsmul, coordSum_nsmul, coordSum_nsmul] at hcs
          simpa [Nat.add_mul] using hcs)
    have hc0 : c = 0 := by simp [hk₂, (by omega : k₂ = 0)]
    rwa [hec, hc0, add_zero]

theorem mem_bigSemigroup_ray_iff {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) (k : ℕ) :
    k • n ∈ bigSemigroup E ↔ k = 0 ∨ minRayMult hτ hn ≤ k := by
  refine ⟨fun hk ↦ if hk0 : k = 0 then Or.inl hk0 else
    Or.inr (minRayMult_le hτ hn (Nat.pos_of_ne_zero hk0) hk), ?_⟩
  rintro (rfl | hmk); · simp
  rw [← Nat.add_sub_of_le hmk, add_nsmul]
  exact bigSemigroup_add_intCone
    (closure_le_bigSemigroup E (AddSubmonoid.subset_closure (minRayMult_nsmul_mem_E hE hτ hn)))
    (nsmul_ne_zero_of_ne_zero (Nat.ne_of_gt (one_le_minRayMult hτ hn)) hn.1)
    ((intCone E).nsmul_mem (ray_mem_intCone hτ hn) _)

theorem inter_E_ray_eq_singleton {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    {e ∈ E | natToRat p e ∈ τ} = {minRayMult hτ hn • n} := by
  have hmE := minRayMult_nsmul_mem_E hE hτ hn
  ext e; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨heE, heτ⟩ ↦ ?_, fun h ↦ h ▸ ⟨hmE, (hn.2 _).mpr ⟨minRayMult hτ hn, rfl⟩⟩⟩
  obtain ⟨k, rfl⟩ := (hn.2 e).mp heτ
  have hmk := ((mem_bigSemigroup_ray_iff hE hτ hn k).mp
    (closure_le_bigSemigroup E (AddSubmonoid.subset_closure heE))).resolve_left
    fun h ↦ (isIncomparable_iff.mp hE).2.1 (k • n) heE (by simp [h])
  exact ((isIncomparable_iff.mp hE).2.2 _ hmE (k • n) heE (leMonoid_iff.mpr
    ⟨(k - minRayMult hτ hn) • n, (intCone E).nsmul_mem (ray_mem_intCone hτ hn) _,
      by rw [← add_nsmul, Nat.add_sub_of_le hmk]⟩)).symm

theorem two_le_minRayMult {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n)
    (hgap : ∃ x : Fin p → ℕ, natToRat p x ∈ τ ∧ x ∉ bigSemigroup E) :
    2 ≤ minRayMult hτ hn := by
  obtain ⟨x, hxτ, hxR⟩ := hgap; obtain ⟨k, rfl⟩ := (hn.2 x).mp hxτ
  have hnot := mt (mem_bigSemigroup_ray_iff hE hτ hn k).mpr hxR
  have hpos := one_le_minRayMult hτ hn; push Not at hnot; omega

theorem minRayMult_sub_one_le_genus {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n) :
    minRayMult hτ hn - 1 ≤ genus (bigSemigroup E) := by
  let Gτ : Finset (Fin p → ℕ) := (Finset.Ico 1 (minRayMult hτ hn)).image (· • n)
  have hsub : (Gτ : Set (Fin p → ℕ)) ⊆ gaps (bigSemigroup E) := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_Ico] at hk
    rw [mem_gaps_iff, intCone_bigSemigroup, mem_bigSemigroup_ray_iff hE hτ hn k]
    exact ⟨(intCone E).nsmul_mem (ray_mem_intCone hτ hn) k, by omega⟩
  rw [genus_def, ← (show Gτ.card = minRayMult hτ hn - 1 by
    rw [Finset.card_image_of_injective _ (nsmul_right_injective hn.1), Nat.card_Ico]),
    ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub
    (isCSemigroup_iff.mp (isCSemigroup_bigSemigroup (isIncomparable_iff.mp hE).1)).2

theorem rayDeformSemigroup_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    {n : Fin p → ℕ} (hn : IsPrimitiveRayGen τ n)
    (hgap : ∃ x : Fin p → ℕ, natToRat p x ∈ τ ∧ x ∉ bigSemigroup E)
    {gtilde : ℕ} (hg : minRayMult hτ hn - 1 ≤ gtilde) :
    let m := minRayMult hτ hn
    let T := rayDeformSemigroup E τ n m gtilde hτ hn (two_le_minRayMult hE hτ hn hgap)
      (minRayMult_nsmul_mem hτ hn) hg
    T ∈ ST E ∧ genus T + (m - 1) = genus (bigSemigroup E) + gtilde ∧
      genus T = genus (bigSemigroup E) - (m - 1) + gtilde := by
  classical
  intro m T
  have hm := two_le_minRayMult hE hτ hn hgap; have hmE := minRayMult_nsmul_mem_E hE hτ hn
  have hn_cone := ray_mem_intCone hτ hn
  have hT_le : T ≤ bigSemigroup E := fun _ hx ↦
    (mem_rayDeformSemigroup_iff.mp hx).elim (·.1) fun ⟨k, hk, hk_eq⟩ ↦ hk_eq ▸
      if hk0 : k = 0 then by simp [hk0] else (mem_bigSemigroup_ray_iff hE hτ hn k).mpr
        (Or.inr ((numStrongSemigroup_min_nonzero hm hg).2 k hk hk0))
  have hE_sub : E ⊆ (T : Set (Fin p → ℕ)) := fun e heE ↦ mem_rayDeformSemigroup_iff.mpr <|
    if heτ : natToRat p e ∈ τ then Or.inr ⟨m, (numStrongSemigroup_min_nonzero hm hg).1,
      by have : e ∈ ({x ∈ E | natToRat p x ∈ τ} : Set (Fin p → ℕ)) := ⟨heE, heτ⟩
         rwa [inter_E_ray_eq_singleton hE hτ hn] at this⟩
    else Or.inl ⟨closure_le_bigSemigroup E (AddSubmonoid.subset_closure heE), heτ⟩
  have hmem_T_nsmul : ∀ k : ℕ, k • n ∈ T ↔ k ∈ numStrongSemigroup m gtilde := fun k ↦ by
    rw [mem_rayDeformSemigroup_iff]
    simp only [(hn.2 (k • n)).mpr ⟨k, rfl⟩, not_true_eq_false, and_false, false_or]
    exact ⟨fun ⟨_, hj, hjk⟩ ↦ (nsmul_right_injective hn.1 hjk) ▸ hj, fun hk ↦ ⟨k, hk, rfl⟩⟩
  let G_out : Set (Fin p → ℕ) := {x ∈ gaps (bigSemigroup E) | natToRat p x ∉ τ}
  let G_τ_big : Set (Fin p → ℕ) := (fun k : ℕ ↦ k • n) '' (Finset.Ico 1 m : Set ℕ)
  let G_τ_T : Set (Fin p → ℕ) :=
    (fun k : ℕ ↦ k • n) '' (Set.univ \ (numStrongSemigroup m gtilde : Set ℕ))
  have hsplit : ∀ (S : AddSubmonoid (Fin p → ℕ)) (Gτ : Set (Fin p → ℕ)),
      (∀ x, natToRat p x ∉ τ → (x ∈ S ↔ x ∈ bigSemigroup E)) →
      intCone (S : Set (Fin p → ℕ)) = intCone E →
      (∀ x, natToRat p x ∈ τ → (x ∈ intCone E ∧ x ∉ S ↔ x ∈ Gτ)) →
      (∀ x ∈ Gτ, natToRat p x ∈ τ) → gaps S = G_out ∪ Gτ := by
    intro S Gτ h_out hint h_in hG_in; ext x; rw [Set.mem_union, mem_gaps_iff, hint]
    by_cases hxτ : natToRat p x ∈ τ
    · exact ⟨fun h ↦ Or.inr ((h_in x hxτ).mp h), fun h ↦ (h_in x hxτ).mpr
        (h.elim (fun ho ↦ absurd hxτ ho.2) id)⟩
    · exact ⟨fun ⟨hxC, hxS⟩ ↦ Or.inl ⟨mem_gaps_iff.mpr ⟨intCone_bigSemigroup (E := E) ▸ hxC,
          (h_out x hxτ).not.mp hxS⟩, hxτ⟩,
        fun h ↦ h.elim (fun ⟨hg, _⟩ ↦ ⟨intCone_bigSemigroup (E := E) ▸ (mem_gaps_iff.mp hg).1,
          (h_out x hxτ).not.mpr (mem_gaps_iff.mp hg).2⟩) fun hg ↦ absurd (hG_in x hg) hxτ⟩
  have hgaps_big : gaps (bigSemigroup E) = G_out ∪ G_τ_big :=
    hsplit (bigSemigroup E) G_τ_big (fun _ _ ↦ Iff.rfl) intCone_bigSemigroup
      (fun x hxτ ↦ ⟨fun ⟨_, hxR⟩ ↦ by
        obtain ⟨k, rfl⟩ := (hn.2 x).mp hxτ
        have h := mt (mem_bigSemigroup_ray_iff hE hτ hn k).mpr hxR; push Not at h
        exact ⟨k, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h.1, h.2⟩, rfl⟩,
        fun ⟨k, hk, hkx⟩ ↦ ⟨hkx ▸ (intCone E).nsmul_mem hn_cone k, hkx ▸
          (mem_bigSemigroup_ray_iff hE hτ hn k).not.mpr (by have := Finset.mem_Ico.mp hk; omega)⟩⟩)
      fun _ ⟨k, _, hk⟩ ↦ hk ▸ (hn.2 _).mpr ⟨k, rfl⟩
  have hgaps_T : gaps T = G_out ∪ G_τ_T :=
    hsplit T G_τ_T (fun x hxτ ↦ ⟨fun h ↦ hT_le h,
        fun h ↦ mem_rayDeformSemigroup_iff.mpr (Or.inl ⟨h, hxτ⟩)⟩)
      (multSet_eq_of_subset_le_bigSemigroup hE hE_sub hT_le).1
      (fun x hxτ ↦ ⟨fun ⟨_, hxT⟩ ↦ let ⟨k, hk⟩ := (hn.2 x).mp hxτ;
          ⟨k, ⟨Set.mem_univ _, fun hm ↦ hxT (hk ▸ (hmem_T_nsmul k).mpr hm)⟩, hk.symm⟩,
        fun ⟨k, hk, hkx⟩ ↦ ⟨hkx ▸ (intCone E).nsmul_mem hn_cone k,
          fun hxT ↦ hk.2 ((hmem_T_nsmul k).mp (by dsimp only at hkx; rwa [hkx]))⟩⟩)
      fun _ ⟨k, _, hk⟩ ↦ hk ▸ (hn.2 _).mpr ⟨k, rfl⟩
  have hfin_out : G_out.Finite :=
    (isCSemigroup_iff.mp (isCSemigroup_bigSemigroup (isIncomparable_iff.mp hE).1)).2.subset
      fun _ h ↦ h.1
  have hfin_T : G_τ_T.Finite := (finite_univ_sdiff_numStrongSemigroup m gtilde).image _
  have hfin_big : G_τ_big.Finite := (Finset.Ico 1 m).finite_toSet.image _
  obtain ⟨_, hT_mult, hT_CS⟩ := csemigroup_mult_of_le_bigSemigroup hE hT_le hE_sub
    (hgaps_T ▸ hfin_out.union hfin_T)
  have hT_strong : IsStrong T := by
    rw [isStrong_iff]; intro x hxT hx0 y hyT hy0 hxy; rw [hT_mult]
    have hxR := hT_le hxT; have hyR := hT_le hyT
    obtain ⟨e, he_mult, hex⟩ := (isStrong_iff.mp (isStrong_bigSemigroup hE)) x hxR hx0 y hyR hy0 hxy
    rw [multSet_bigSemigroup hE] at he_mult; obtain ⟨c, hcR, hsum⟩ := leMonoid_iff.mp hex
    by_cases hcτ : natToRat p c ∈ τ
    · by_cases he_mn : e = m • n
      · subst he_mn
        have hxy_rat : natToRat p x + natToRat p y ∈ τ := by
          rw [← map_add, ← hsum, map_add]; exact τ.add_mem ((hn.2 _).mpr ⟨m, rfl⟩) hcτ
        have hxr := mem_intCone_iff_mem_ratCone.mp (bigSemigroup_le_intCone E hxR)
        have hyr := mem_intCone_iff_mem_ratCone.mp (bigSemigroup_le_intCone E hyR)
        obtain ⟨k₁, rfl⟩ := (hn.2 x).mp (hτ.isFaceOf.mem_of_add_mem_left hxr hyr hxy_rat)
        obtain ⟨k₂, rfl⟩ := (hn.2 y).mp (hτ.isFaceOf.mem_of_add_mem_right hxr hyr hxy_rat)
        obtain ⟨hm_le, hk_diff⟩ := numStrongSemigroup_isStrong hm hg k₁ ((hmem_T_nsmul k₁).mp hxT)
          (fun h ↦ hx0 (by simp [h])) k₂ ((hmem_T_nsmul k₂).mp hyT)
          (fun h ↦ hy0 (by simp [h])) (fun h ↦ hxy (by simp [h]))
        exact ⟨m • n, hmE, leMonoid_iff.mpr ⟨(k₁ + k₂ - m) • n, (hmem_T_nsmul _).mpr hk_diff,
          by rw [← add_nsmul, Nat.add_sub_of_le hm_le, add_nsmul]⟩⟩
      · have heτ : natToRat p e ∉ τ := fun heτ ↦ he_mn <| by
          have : e ∈ ({z ∈ E | natToRat p z ∈ τ} : Set (Fin p → ℕ)) := ⟨he_mult, heτ⟩
          rwa [inter_E_ray_eq_singleton hE hτ hn] at this
        have hc0 : c ≠ 0 := fun hc0 ↦ add_ne_of_mem_E hE hxR hx0 hyR hy0 he_mult
          (by simpa [hc0] using hsum.symm)
        obtain ⟨k, rfl⟩ := (hn.2 c).mp hcτ
        have hmk := ((mem_bigSemigroup_ray_iff hE hτ hn k).mp hcR).resolve_left
          fun h ↦ hc0 (by simp [h])
        have hc'τ : natToRat p (e + (k - m) • n) ∉ τ := fun hc'τ ↦ heτ <|
          hτ.isFaceOf.mem_of_add_mem_left (mem_intCone_iff_mem_ratCone.mp (subset_intCone he_mult))
            (mem_intCone_iff_mem_ratCone.mp ((intCone E).nsmul_mem hn_cone _))
            (map_add (natToRat p) _ _ ▸ hc'τ)
        refine ⟨m • n, hmE, leMonoid_iff.mpr ⟨e + (k - m) • n, mem_rayDeformSemigroup_iff.mpr
          (Or.inl ⟨bigSemigroup_add_intCone (closure_le_bigSemigroup E
            (AddSubmonoid.subset_closure he_mult)) ((isIncomparable_iff.mp hE).2.1 e he_mult)
            ((intCone E).nsmul_mem hn_cone _), hc'τ⟩), ?_⟩⟩
        calc m • n + (e + (k - m) • n) = e + (m • n + (k - m) • n) := by abel
          _ = e + k • n := by rw [← add_nsmul, Nat.add_sub_of_le hmk]
          _ = x + y := hsum
    · exact ⟨e, he_mult, leMonoid_iff.mpr ⟨c, mem_rayDeformSemigroup_iff.mpr (Or.inl ⟨hcR, hcτ⟩),
        hsum⟩⟩
  have hdisj : ∀ S, S = G_τ_big ∨ S = G_τ_T → Disjoint G_out S := by
    rintro S (rfl | rfl) <;> exact Set.disjoint_left.mpr fun _ hx ⟨k, _, hk⟩ ↦
      hx.2 (hk ▸ (hn.2 _).mpr ⟨k, rfl⟩)
  have hcard_big : G_τ_big.ncard = m - 1 := by
    rw [show G_τ_big = ((Finset.Ico 1 m).image (· • n) : Set (Fin p → ℕ)) by
      simp [G_τ_big, Finset.coe_image], Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (nsmul_right_injective hn.1), Nat.card_Ico]
  have hcard_T : G_τ_T.ncard = gtilde := by
    rw [show G_τ_T = (fun k ↦ k • n) '' (Set.univ \ (numStrongSemigroup m gtilde : Set ℕ)) from rfl,
      Set.ncard_image_of_injective _ (nsmul_right_injective hn.1), numStrongSemigroup_gaps_ncard hm]
  have hgenus_big : genus (bigSemigroup E) = G_out.ncard + (m - 1) := by
    rw [genus_def, hgaps_big, Set.ncard_union_eq (hdisj _ (Or.inl rfl)) hfin_out hfin_big,
      hcard_big]
  have hgenus_T : genus T = G_out.ncard + gtilde := by
    rw [genus_def, hgaps_T, Set.ncard_union_eq (hdisj _ (Or.inr rfl)) hfin_out hfin_T, hcard_T]
  exact ⟨mem_ST_iff.mpr ⟨hT_CS, hT_strong, hT_mult⟩, by omega, by omega⟩

end IncompleteRay

/-! ### Cone Zonotope, Supporting Hyperplanes, Special Lines, and `\ref{AconLineaMinimal}` -/

section SpecialLinesAndLineDeformation

/-- The zonotope $\mathcal{A} = \{ \sum_{\tau \in \Omega} \lambda_\tau n_\tau \mid 0 \le
\lambda_\tau \le 1 \} \cap \mathbb{N}^p$. -/
noncomputable def coneZonotope {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    Set (Fin p → ℕ) :=
  {x : Fin p → ℕ | ∃ α : PointedCone ℚ (Fin p → ℚ) → ℚ,
    (∀ τ ∈ extremalRays E, 0 ≤ α τ ∧ α τ ≤ 1) ∧
      natToRat p x = ∑ τ ∈ (finite_extremalRays hE).toFinset, α τ • natToRat p (rayGen E τ)}

theorem coneZonotope_def {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    coneZonotope hE =
      {x : Fin p → ℕ | ∃ α : PointedCone ℚ (Fin p → ℚ) → ℚ,
        (∀ τ ∈ extremalRays E, 0 ≤ α τ ∧ α τ ≤ 1) ∧
          natToRat p x =
            ∑ τ ∈ (finite_extremalRays hE).toFinset, α τ • natToRat p (rayGen E τ)} := by
  rw [coneZonotope]

lemma mem_coneZonotope_iff {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) {x : Fin p → ℕ} :
    x ∈ coneZonotope hE ↔ ∃ α : PointedCone ℚ (Fin p → ℚ) → ℚ,
      (∀ τ ∈ extremalRays E, 0 ≤ α τ ∧ α τ ≤ 1) ∧
        natToRat p x = ∑ τ ∈ (finite_extremalRays hE).toFinset, α τ • natToRat p (rayGen E τ) := by
  rw [coneZonotope_def, Set.mem_ofPred_eq]

theorem finite_coneZonotope {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    (coneZonotope hE).Finite := by
  let N : ℕ := ∑ τ ∈ (finite_extremalRays hE).toFinset, coordSum (rayGen E τ)
  refine (finite_coordSum_le p N).subset fun x hx ↦ (Nat.cast_le (α := ℚ)).mp ?_
  obtain ⟨α, hα, hsum⟩ := (mem_coneZonotope_iff hE).mp hx
  rw [show (coordSum x : ℚ) = ∑ j : Fin p, natToRat p x j by rw [coordSum_def]; simp, hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, natToRat_apply]
  rw [Finset.sum_comm]
  calc ∑ τ ∈ (finite_extremalRays hE).toFinset, ∑ j : Fin p, α τ * (rayGen E τ j : ℚ)
      = ∑ τ ∈ (finite_extremalRays hE).toFinset, α τ * ∑ j : Fin p, (rayGen E τ j : ℚ) :=
        Finset.sum_congr rfl fun τ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ τ ∈ (finite_extremalRays hE).toFinset, 1 * ∑ j : Fin p, (rayGen E τ j : ℚ) :=
        Finset.sum_le_sum fun τ hτ ↦ mul_le_mul_of_nonneg_right
          (hα τ ((Set.Finite.mem_toFinset _).mp hτ)).2
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    _ = (N : ℚ) := by simp [N, coordSum_def]

theorem coneZonotope_subset_intCone {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    coneZonotope hE ⊆ (intCone E : Set (Fin p → ℕ)) := fun _ hx ↦ by
  obtain ⟨α, hα, hsum⟩ := (mem_coneZonotope_iff hE).mp hx
  rw [SetLike.mem_coe, mem_intCone_iff_mem_ratCone, hsum]
  refine (ratCone E).sum_mem fun τ hτ ↦ ?_
  have hτ_mem := (Set.Finite.mem_toFinset (finite_extremalRays hE)).mp hτ
  exact (ratCone E).smul_mem (hα τ hτ_mem).1
    (mem_intCone_iff_mem_ratCone.mp (rayGen_mem_intCone (mem_extremalRays_iff.mp hτ_mem)))

theorem rayGen_mem_coneZonotope {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    rayGen E τ ∈ coneZonotope hE := by
  classical
  rw [mem_coneZonotope_iff]
  refine ⟨fun σ ↦ if σ = τ then 1 else 0, fun σ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single τ (fun σ _ hne ↦ by simp [hne])
    (fun hnot ↦ (hnot ((Set.Finite.mem_toFinset _).mpr (mem_extremalRays_iff.mpr hτ))).elim)]
  simp

/-- Supporting integral hyperplane projection data for an extremal ray `τ` of `ratCone E`. -/
@[ext]
structure SupportingRayProjection {p : ℕ} (E : Set (Fin p → ℕ))
    (τ : PointedCone ℚ (Fin p → ℚ)) where
  /-- The `p - 1` supporting integral linear forms defining the line of `τ`. -/
  forms : Fin (p - 1) → (Fin p → ℤ) →+ ℤ
  /-- Nonnegativity of each supporting form on `intCone E`. -/
  nonneg_on_intCone : ∀ z ∈ intCone E, ∀ i : Fin (p - 1), 0 ≤ forms i (natToInt p z)
  /-- The common kernel in `ℤ^p` equals the rational line generated by `rayGen E τ`. -/
  ker_iff : ∀ z : Fin p → ℤ, (∀ i : Fin (p - 1), forms i z = 0) ↔
    (fun j ↦ (z j : ℚ)) ∈ (ℚ ∙ natToRat p (rayGen E τ))

private lemma rat_forms_to_integral_forms {p : ℕ} (E : Set (Fin p → ℕ))
    (u : Fin p → ℚ) (ψ : Fin (p - 1) → Module.Dual ℚ (Fin p → ℚ))
    (hψ_nn : ∀ x ∈ ratCone E, ∀ i, 0 ≤ ψ i x)
    (hψ_ker : ∀ z : Fin p → ℚ, (∀ i, ψ i z = 0) ↔ z ∈ (ℚ ∙ u)) :
    ∃ forms : Fin (p - 1) → (Fin p → ℤ) →+ ℤ,
      (∀ z ∈ intCone E, ∀ i, 0 ≤ forms i (natToInt p z)) ∧
        (∀ z : Fin p → ℤ, (∀ i, forms i z = 0) ↔ (fun j ↦ (z j : ℚ)) ∈ (ℚ ∙ u)) := by
  let D : Fin (p - 1) → ℕ := fun i ↦ ∏ j : Fin p, (ψ i (Pi.single j 1)).den
  have hD_pos : ∀ i, 0 < D i := fun i ↦ Finset.prod_pos fun j _ ↦ (ψ i (Pi.single j 1)).den_pos
  have hD_int : ∀ i (j : Fin p),
      (((D i : ℚ) * ψ i (Pi.single j 1)).num : ℚ) = (D i : ℚ) * ψ i (Pi.single j 1) := by
    intro i j; let q := ψ i (Pi.single j 1)
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun k : Fin p ↦ (ψ i (Pi.single k 1)).den)
      (Finset.mem_univ j)
    have heq : (D i : ℚ) * q = ((q.num * (m : ℤ) : ℤ) : ℚ) := by
      have hDm : (D i : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
      rw [hDm]; push_cast; rw [mul_right_comm, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    rw [heq, Rat.num_intCast]
  let forms : Fin (p - 1) → (Fin p → ℤ) →+ ℤ := fun i ↦
    { toFun := fun z ↦ ∑ j : Fin p, z j * ((D i : ℚ) * ψ i (Pi.single j 1)).num
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  have hcast : ∀ i (z : Fin p → ℤ),
      ((forms i z : ℤ) : ℚ) = (D i : ℚ) * ψ i (fun j ↦ (z j : ℚ)) := fun i z ↦ by
    have hd : (fun j ↦ (z j : ℚ)) = ∑ j : Fin p, (z j : ℚ) • Pi.single j (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    dsimp only [forms, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; push_cast
    conv_rhs => rw [hd, map_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hD_int i j]; ring
  refine ⟨forms, fun z hz i ↦ (Int.cast_nonneg_iff (R := ℚ)).mp ?_, fun z ↦ ?_⟩
  · have hr : (fun j ↦ ((natToInt p z j : ℤ) : ℚ)) = natToRat p z := funext fun j ↦ by simp
    rw [hcast i (natToInt p z), hr]
    exact mul_nonneg (Nat.cast_nonneg _) (hψ_nn _ (mem_intCone_iff_mem_ratCone.mp hz) i)
  · have hiff : ∀ i, forms i z = 0 ↔ ψ i (fun j ↦ (z j : ℚ)) = 0 := fun i ↦ by
      rw [← Int.cast_eq_zero (α := ℚ), hcast i z, mul_eq_zero]
      simp [Nat.cast_ne_zero.mpr (hD_pos i).ne']
    simp only [hiff]; exact hψ_ker (fun j ↦ (z j : ℚ))

theorem exists_supportingRayProjection {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    Nonempty (SupportingRayProjection E τ) := by
  classical
  let u : Fin p → ℚ := natToRat p (rayGen E τ)
  have hu0 : u ≠ 0 := fun h ↦ rayGen_ne_zero hτ (natToRat_injective p (by simpa [u] using h))
  have hτ_eq : τ = (ℚ ∙₊ u) := eq_hull_natToRat_rayGen hτ
  have hC_fg : (ratCone E).FG := ratCone_fg hE
  obtain ⟨φ₀, hφ₀_nn, hφ₀_ker⟩ := hτ.isFaceOf.exists_nonneg_linear_inf_ker hC_fg
  have hφ₀_u : φ₀ u = 0 := (hφ₀_ker ▸ (hτ_eq ▸ PointedCone.subset_hull rfl)).2
  let L : Submodule ℚ (Fin p → ℚ) := ℚ ∙ u
  let A : Submodule ℚ (Module.Dual ℚ (Fin p → ℚ)) := L.dualAnnihilator
  have hfin_A : Module.finrank ℚ A = p - 1 := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq L
    rw [finrank_span_singleton hu0, Module.finrank_fin_fun] at this
    change Module.finrank ℚ L.dualAnnihilator = p - 1; omega
  let b : Module.Basis (Fin (p - 1)) ℚ A := Module.finBasisOfFinrankEq ℚ A hfin_A
  have hφ₀A : φ₀ ∈ A := (Submodule.mem_dualAnnihilator φ₀).mpr fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [map_smul, hφ₀_u]
  have build : ∀ ψA : Fin (p - 1) → A,
      (∀ x ∈ ratCone E, ∀ i, 0 ≤ (ψA i : Module.Dual ℚ (Fin p → ℚ)) x) →
      Submodule.span ℚ (Set.range ψA) = ⊤ → Nonempty (SupportingRayProjection E τ) := by
    intro ψA hnn hspan
    have hker : ∀ z : Fin p → ℚ, (∀ i, (ψA i : Module.Dual ℚ (Fin p → ℚ)) z = 0) ↔ z ∈ L := by
      refine fun z ↦ ⟨fun hz ↦ by_contra fun hzL ↦ ?_,
        fun hzL i ↦ (Submodule.mem_dualAnnihilator _).mp (ψA i).2 z hzL⟩
      obtain ⟨f, hfz, hfL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzL inferInstance
      have hfA : f ∈ A := (Submodule.mem_dualAnnihilator f).mpr fun y hy ↦
        (Submodule.mem_bot ℚ).mp (hfL ▸ Submodule.mem_map_of_mem hy)
      let K : Submodule ℚ A := LinearMap.ker ((Module.Dual.eval ℚ (Fin p → ℚ) z).comp A.subtype)
      have hle : (⊤ : Submodule ℚ A) ≤ K :=
        hspan ▸ Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hz i)
      exact hfz (hle Submodule.mem_top : (⟨f, hfA⟩ : A) ∈ K)
    obtain ⟨forms, hf_nn, hf_ker⟩ := rat_forms_to_integral_forms E u
      (fun i ↦ (ψA i : Module.Dual ℚ (Fin p → ℚ))) hnn hker
    exact ⟨⟨forms, hf_nn, hf_ker⟩⟩
  by_cases hφ₀_zero : φ₀ = 0
  · refine build b (fun x hx i ↦ ?_) b.span_eq
    have hxτ : x ∈ τ := hφ₀_ker ▸ ⟨hx, by simp [hφ₀_zero]⟩
    rw [(Submodule.mem_dualAnnihilator _).mp (b i).2 x
      (PointedCone.hull_le_span ℚ {u} (hτ_eq ▸ hxτ))]
  · let φ₀A : A := ⟨φ₀, hφ₀A⟩; let c := b.repr φ₀A
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (p - 1), c i₀ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hφ₀_zero (congrArg Subtype.val (b.repr.injective
        ((Finsupp.ext hno).trans (map_zero _).symm)))
    have hN : ∀ i, ∃ N : ℕ, ∀ x ∈ ratCone E,
        0 ≤ (b i : Module.Dual ℚ (Fin p → ℚ)) x + N • φ₀ x := fun i ↦
      PointedCone.FG.exists_nonneg_add_nsmul hC_fg hφ₀_nn fun x hxC hφx ↦ by
        have hxτ : x ∈ τ := hφ₀_ker ▸ ⟨hxC, hφx⟩
        rw [(Submodule.mem_dualAnnihilator _).mp (b i).2 x
          (PointedCone.hull_le_span ℚ {u} (hτ_eq ▸ hxτ))]
    choose N hN_nn using hN
    let ψA : Fin (p - 1) → A := fun i ↦ if i = i₀ then φ₀A else b i + (N i : ℚ) • φ₀A
    refine build ψA (fun x hx i ↦ by
      dsimp only [ψA]; split_ifs
      · exact hφ₀_nn x hx
      · simpa only [Submodule.coe_add, Submodule.coe_smul, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul] using hN_nn i x hx) ?_
    let S := Submodule.span ℚ (Set.range ψA)
    have hφS : φ₀A ∈ S :=
      (show φ₀A = ψA i₀ by simp [ψA]) ▸ Submodule.subset_span (Set.mem_range_self i₀)
    have hb_ne : ∀ i ≠ i₀, b i ∈ S := fun i hne ↦ by
      have hi : ψA i = b i + (N i : ℚ) • φ₀A := by simp [ψA, hne]
      simpa [hi] using S.sub_mem (Submodule.subset_span (Set.mem_range_self i))
        (S.smul_mem (N i : ℚ) hφS)
    have hbi₀ : b i₀ ∈ S := by
      have heq : c i₀ • b i₀ = φ₀A - ∑ i ∈ Finset.univ.erase i₀, c i • b i := by
        rw [← b.sum_repr φ₀A, ← Finset.add_sum_erase Finset.univ (fun i ↦ c i • b i)
          (Finset.mem_univ i₀)]; simp
      have hci₀ : c i₀ • b i₀ ∈ S := heq ▸ S.sub_mem hφS
        (S.sum_mem fun i hi ↦ S.smul_mem _ (hb_ne i (Finset.mem_erase.mp hi).1))
      exact inv_smul_smul₀ hi₀ (b i₀) ▸ S.smul_mem (c i₀)⁻¹ hci₀
    exact le_antisymm le_top (b.span_eq ▸ Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact (eq_or_ne i i₀).elim (fun h ↦ h ▸ hbi₀) (hb_ne i)))

/-- The $\alpha$-parallel line $\upsilon_\tau(\alpha) \subseteq \mathbb{Z}^p$. -/
def parallelLine {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) (α : Fin (p - 1) → ℤ) : Set (Fin p → ℤ) :=
  {x : Fin p → ℤ | ∀ i : Fin (p - 1), P.forms i x = α i}

theorem parallelLine_def {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) (α : Fin (p - 1) → ℤ) :
    parallelLine P α = {x : Fin p → ℤ | ∀ i : Fin (p - 1), P.forms i x = α i} := by
  rw [parallelLine]

/-- The projection $\Upsilon_\tau(z) = (h_\tau^{(1)}(z), \ldots, h_\tau^{(p-1)}(z)) \in
\mathbb{N}^{p-1}$ (exact for $z \in \mathcal{C}(E)$). -/
def upsilonProj {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) (z : Fin p → ℕ) : Fin (p - 1) → ℕ :=
  fun i ↦ (P.forms i (natToInt p z)).toNat

theorem upsilonProj_def {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) (z : Fin p → ℕ) :
    upsilonProj P z = fun i ↦ (P.forms i (natToInt p z)).toNat := by
  funext i; rw [upsilonProj]

@[simp]
lemma upsilonProj_apply {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) (z : Fin p → ℕ) (i : Fin (p - 1)) :
    upsilonProj P z i = (P.forms i (natToInt p z)).toNat := by rw [upsilonProj]

@[simp]
lemma upsilonProj_zero {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) : upsilonProj P 0 = 0 := by ext i; simp

theorem mem_parallelLine_natToInt_iff {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) {z : Fin p → ℕ} (hz : z ∈ intCone E)
    (α : Fin (p - 1) → ℕ) :
    natToInt p z ∈ parallelLine P (fun i ↦ (α i : ℤ)) ↔ upsilonProj P z = α := by
  rw [parallelLine_def, Set.mem_ofPred_eq, funext_iff]; refine forall_congr' fun i ↦ ?_
  have hnn := P.nonneg_on_intCone z hz i; simp only [upsilonProj_apply]; omega

theorem upsilonProj_add_of_mem {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) {x y : Fin p → ℕ}
    (hx : x ∈ intCone E) (hy : y ∈ intCone E) :
    upsilonProj P (x + y) = upsilonProj P x + upsilonProj P y := by
  ext i; have := P.nonneg_on_intCone x hx i; have := P.nonneg_on_intCone y hy i
  simp only [upsilonProj_apply, Pi.add_apply, map_add]; omega

theorem upsilonProj_nsmul_of_mem {p : ℕ} {E : Set (Fin p → ℕ)} {τ : PointedCone ℚ (Fin p → ℚ)}
    (P : SupportingRayProjection E τ) {x : Fin p → ℕ} (hx : x ∈ intCone E) (k : ℕ) :
    upsilonProj P (k • x) = k • upsilonProj P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, upsilonProj_add_of_mem P ((intCone E).nsmul_mem hx k) hx, ih, succ_nsmul]

theorem upsilonProj_sum_of_mem {p : ℕ} {ι : Type*} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (P : SupportingRayProjection E τ) (s : Finset ι)
    (f : ι → Fin p → ℕ) (hf : ∀ a ∈ s, f a ∈ intCone E) :
    upsilonProj P (∑ a ∈ s, f a) = ∑ a ∈ s, upsilonProj P (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ b ∈ s, f b ∈ intCone E := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      upsilonProj_add_of_mem P (hf a (Finset.mem_insert_self a s)) ((intCone E).sum_mem hs), ih hs]

theorem upsilonProj_eq_zero_iff_mem_ray {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    (P : SupportingRayProjection E τ) {z : Fin p → ℕ} (hz : z ∈ intCone E) :
    upsilonProj P z = 0 ↔ natToRat p z ∈ τ := by
  constructor
  · intro hz0
    have hforms0 : ∀ i : Fin (p - 1), P.forms i (natToInt p z) = 0 := fun i ↦ by
      have hnn := P.nonneg_on_intCone z hz i
      have hto : (P.forms i (natToInt p z)).toNat = 0 := by simpa using congrFun hz0 i
      omega
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ((P.ker_iff (natToInt p z)).mp hforms0)
    have hq0 : 0 ≤ q := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (rayGen_ne_zero hτ)
      have hj_eq := congrFun hq j₀
      simp only [Pi.smul_apply, smul_eq_mul, natToRat_apply] at hj_eq
      exact (mul_nonneg_iff_of_pos_right (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀))).mp
        (by rw [hj_eq, natToInt_apply]; exact Nat.cast_nonneg (z j₀))
    rw [eq_hull_natToRat_rayGen hτ]
    exact PointedCone.mem_hull_singleton.mpr ⟨q, hq0, funext fun j ↦ by simpa using congrFun hq j⟩
  · intro hzτ
    obtain ⟨k, rfl⟩ := (mem_ray_iff_exists_nsmul hτ z).mp hzτ
    have h0 := (P.ker_iff (natToInt p (k • rayGen E τ))).mpr
      (Submodule.mem_span_singleton.mpr ⟨(k : ℚ), funext fun j ↦ by simp⟩)
    ext i; rw [upsilonProj_apply, h0 i]; rfl

theorem upsilonProj_rayGen {p : ℕ} {E : Set (Fin p → ℕ)}
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ)
    (P : SupportingRayProjection E τ) : upsilonProj P (rayGen E τ) = 0 :=
  (upsilonProj_eq_zero_iff_mem_ray hτ P (rayGen_mem_intCone hτ)).mpr
    ((mem_ray_iff_exists_nsmul hτ _).mpr ⟨1, (one_smul ℕ _).symm⟩)

/-- The submonoid $T_\tau \subseteq \mathbb{N}^{p-1}$ generated by
$\{\Upsilon_\tau(z) \mid z \in \mathcal{A}\}$. -/
noncomputable def specialLineSubmonoid {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (P : SupportingRayProjection E τ) :
    AddSubmonoid (Fin (p - 1) → ℕ) :=
  AddSubmonoid.closure (upsilonProj P '' coneZonotope hE)

theorem specialLineSubmonoid_def {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (P : SupportingRayProjection E τ) :
    specialLineSubmonoid hE P = AddSubmonoid.closure (upsilonProj P '' coneZonotope hE) := by
  rw [specialLineSubmonoid]

theorem fg_specialLineSubmonoid {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (P : SupportingRayProjection E τ) :
    (specialLineSubmonoid hE P).FG := by
  have hfin := (finite_coneZonotope hE).image (upsilonProj P)
  rw [specialLineSubmonoid_def]
  exact AddSubmonoid.isAddFG_iff.mpr ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem upsilonProj_mem_specialLineSubmonoid {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite)
    {τ : PointedCone ℚ (Fin p → ℚ)} (P : SupportingRayProjection E τ)
    {z : Fin p → ℕ} (hz : z ∈ intCone E) :
    upsilonProj P z ∈ specialLineSubmonoid hE P := by
  classical
  let Ωfin := (finite_extremalRays hE).toFinset
  obtain ⟨β, hβ_nn, hβ_sum⟩ := exists_extremalRay_coeffs hE hz
  let k : PointedCone ℚ (Fin p → ℚ) → ℕ := fun σ ↦ ⌊β σ⌋.toNat
  let α : PointedCone ℚ (Fin p → ℚ) → ℚ := fun σ ↦ β σ - (k σ : ℚ)
  have hα_bounds : ∀ σ ∈ extremalRays E, 0 ≤ α σ ∧ α σ ≤ 1 := fun σ hσ ↦ by
    have hk_eq : (k σ : ℚ) = (⌊β σ⌋ : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hβ_nn σ hσ))
    have := Int.floor_le (β σ); have := Int.lt_floor_add_one (β σ)
    dsimp only [α]; rw [hk_eq]; exact ⟨by linarith, by linarith⟩
  let aInt : Fin p → ℤ := fun j ↦
    natToInt p z j - ∑ σ ∈ Ωfin, (k σ : ℤ) * natToInt p (rayGen E σ) j
  have haRat : ∀ j : Fin p, (aInt j : ℚ) = ∑ σ ∈ Ωfin, α σ * (rayGen E σ j : ℚ) := fun j ↦ by
    have hzj := congrFun hβ_sum j
    simp only [natToRat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzj
    dsimp only [aInt]; simp only [natToInt_apply]; push_cast
    rw [hzj, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by dsimp only [α]; simp [sub_mul]
  let a : Fin p → ℕ := fun j ↦ (aInt j).toNat
  have ha_int : ∀ j : Fin p, (a j : ℤ) = aInt j := fun j ↦
    Int.toNat_of_nonneg ((Int.cast_nonneg_iff (R := ℚ)).mp (haRat j ▸ Finset.sum_nonneg
      fun σ hσ ↦ mul_nonneg (hα_bounds σ ((Set.Finite.mem_toFinset _).mp hσ)).1
        (Nat.cast_nonneg _)))
  have hz_eq : z = a + ∑ σ ∈ Ωfin, k σ • rayGen E σ := natToInt_injective p (by
    ext j; simp only [natToInt_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ha_int j]
    dsimp only [aInt]; simp [natToInt_apply])
  have ha_zono : a ∈ coneZonotope hE := (mem_coneZonotope_iff hE).mpr ⟨α, hα_bounds, by
    ext j; dsimp only [Ωfin] at haRat
    simp only [natToRat_apply, show (a j : ℚ) = ((a j : ℤ) : ℚ) by simp, ha_int j, haRat j,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]⟩
  have hgen_cone : ∀ σ ∈ Ωfin, k σ • rayGen E σ ∈ intCone E := fun σ hσ ↦
    (intCone E).nsmul_mem (rayGen_mem_intCone (mem_extremalRays_iff.mp
      ((Set.Finite.mem_toFinset _).mp hσ))) _
  rw [hz_eq, upsilonProj_add_of_mem P (coneZonotope_subset_intCone hE ha_zono)
      ((intCone E).sum_mem hgen_cone),
    upsilonProj_sum_of_mem P Ωfin (fun σ ↦ k σ • rayGen E σ) hgen_cone]
  refine (specialLineSubmonoid hE P).add_mem (AddSubmonoid.subset_closure ⟨a, ha_zono, rfl⟩)
    ((specialLineSubmonoid hE P).sum_mem fun σ hσ ↦ ?_)
  have hσ_ray := mem_extremalRays_iff.mp ((Set.Finite.mem_toFinset _).mp hσ)
  rw [upsilonProj_nsmul_of_mem P (rayGen_mem_intCone hσ_ray)]
  exact (specialLineSubmonoid hE P).nsmul_mem
    (AddSubmonoid.subset_closure ⟨rayGen E σ, rayGen_mem_coneZonotope hE hσ_ray, rfl⟩) _

private lemma rayGen_mem_E_of_ray_complete {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    (hrays : ∀ τ ∈ extremalRays E, ∀ x : Fin p → ℕ, natToRat p x ∈ τ → x ∈ bigSemigroup E)
    {τ : PointedCone ℚ (Fin p → ℚ)} (hτ : (ratCone E).IsExtremalRay τ) :
    rayGen E τ ∈ E := by
  have hn := isPrimitiveRayGen_rayGen hτ
  have hmem : 1 • rayGen E τ ∈ bigSemigroup E := by
    simpa only [one_smul] using hrays τ (mem_extremalRays_iff.mpr hτ) (rayGen E τ)
      ((mem_ray_iff_exists_nsmul hτ _).mpr ⟨1, (one_smul ℕ _).symm⟩)
  simpa [le_antisymm (minRayMult_le hτ hn le_rfl hmem) (one_le_minRayMult hτ hn)] using
    minRayMult_nsmul_mem_E hE hτ hn

section LineDeform

variable {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
  (hrays : ∀ τ ∈ extremalRays E, ∀ x : Fin p → ℕ, natToRat p x ∈ τ → x ∈ bigSemigroup E)
  {τ' : PointedCone ℚ (Fin p → ℚ)} (hτ' : (ratCone E).IsExtremalRay τ')
  (P : SupportingRayProjection E τ') {a : Fin p → ℕ}
  (ha : a ∈ extraGensSet (bigSemigroup E))
  (hspec : upsilonProj P a ∈ msgSet (specialLineSubmonoid (isIncomparable_iff.mp hE).1 P))

include hE hrays hτ' P ha hspec

private lemma extraGen_eq_rayGen_add_gap :
    ∃ z ∈ gaps (bigSemigroup E), a = rayGen E τ' + z := by
  have ha_pair := mem_extraGensSet_iff.mp ha; have ha_msg := mem_msgSet_iff.mp ha_pair.1
  have ha_not_E : a ∉ E := by rw [← multSet_bigSemigroup hE]; exact ha_pair.2
  have ha_big := ha_msg.1; rw [mem_bigSemigroup_iff] at ha_big
  rcases ha_big with rfl | ⟨e', he', z, hz_cone, haz⟩
  · exact (ha_msg.2.1 rfl).elim
  · have hz_not : z ∉ bigSemigroup E := fun hz_big ↦ ha_not_E <|
      (ha_msg.2.2 e' (closure_le_bigSemigroup E (AddSubmonoid.subset_closure he'))
        ((isIncomparable_iff.mp hE).2.1 e' he') (leMonoid_iff.mpr ⟨z, hz_big, haz.symm⟩)) ▸ he'
    have he'_cone := subset_intCone he'
    have hu_sum : upsilonProj P a = upsilonProj P e' + upsilonProj P z := by
      rw [haz, upsilonProj_add_of_mem P he'_cone hz_cone]
    have hor : upsilonProj P e' = 0 ∨ upsilonProj P z = 0 := by
      by_cases h0 : upsilonProj P e' = 0; · exact Or.inl h0
      have heq := (mem_msgSet_iff.mp hspec).2.2 _
        (upsilonProj_mem_specialLineSubmonoid (isIncomparable_iff.mp hE).1 P he'_cone) h0
        (leMonoid_iff.mpr ⟨upsilonProj P z,
          upsilonProj_mem_specialLineSubmonoid (isIncomparable_iff.mp hE).1 P hz_cone, hu_sum.symm⟩)
      exact Or.inr (add_left_cancel (a := upsilonProj P e') (by simpa [heq] using hu_sum.symm))
    rcases hor with he'0 | hz0
    · obtain ⟨k, hk⟩ := (mem_ray_iff_exists_nsmul hτ' e').mp
        ((upsilonProj_eq_zero_iff_mem_ray hτ' P he'_cone).mp he'0)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦
        (isIncomparable_iff.mp hE).2.1 e' he' (by simp [hk, h])
      have hneq : rayGen E τ' = e' := (isIncomparable_iff.mp hE).2.2 _
        (rayGen_mem_E_of_ray_complete hE hrays hτ') e' he' (leMonoid_iff.mpr ⟨(k - 1) • rayGen E τ',
          (intCone E).nsmul_mem (rayGen_mem_intCone hτ') _, by
            conv_lhs => lhs; rw [← one_smul ℕ (rayGen E τ')]
            rw [← add_nsmul, Nat.add_sub_of_le hk1, ← hk]⟩)
      exact ⟨z, by rw [mem_gaps_iff, intCone_bigSemigroup]; exact ⟨hz_cone, hz_not⟩,
        hneq.symm ▸ haz⟩
    · exact (hz_not (hrays τ' (mem_extremalRays_iff.mpr hτ') z
        ((upsilonProj_eq_zero_iff_mem_ray hτ' P hz_cone).mp hz0))).elim

private lemma not_add_eq_shift_of_rayShiftRemove {k j : ℕ} (hjk : j ≤ k) {x y : Fin p → ℕ}
    (hxR : x ∈ bigSemigroup E) (hx0 : x ≠ 0) (hx_not : ¬ ∃ i < k, x = a + i • rayGen E τ')
    (hyR : y ∈ bigSemigroup E) (hy0 : y ≠ 0) (hy_not : ¬ ∃ i < k, y = a + i • rayGen E τ')
    (hxy : x + y = a + j • rayGen E τ') : False := by
  let n := rayGen E τ'
  have hnR : n ∈ bigSemigroup E := closure_le_bigSemigroup E
    (AddSubmonoid.subset_closure (rayGen_mem_E_of_ray_complete hE hrays hτ'))
  have ha_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
  have hx_cone := bigSemigroup_le_intCone E hxR; have hy_cone := bigSemigroup_le_intCone E hyR
  have hu_xy : upsilonProj P x + upsilonProj P y = upsilonProj P a := by
    rw [← upsilonProj_add_of_mem P hx_cone hy_cone, hxy,
      upsilonProj_add_of_mem P (bigSemigroup_le_intCone E ha_msg.1)
        ((intCone E).nsmul_mem (rayGen_mem_intCone hτ') j),
      upsilonProj_nsmul_of_mem P (rayGen_mem_intCone hτ') j, upsilonProj_rayGen hτ' P,
      smul_zero, add_zero]
  have hzero : upsilonProj P x = 0 ∨ upsilonProj P y = 0 := by
    by_cases h0 : upsilonProj P x = 0; · exact Or.inl h0
    have heq := (mem_msgSet_iff.mp hspec).2.2 _
      (upsilonProj_mem_specialLineSubmonoid (isIncomparable_iff.mp hE).1 P hx_cone) h0
      (leMonoid_iff.mpr ⟨upsilonProj P y,
        upsilonProj_mem_specialLineSubmonoid (isIncomparable_iff.mp hE).1 P hy_cone, hu_xy⟩)
    exact Or.inr (add_left_cancel (a := upsilonProj P x) (by simpa [heq] using hu_xy))
  have hcontra : ∀ {u v : Fin p → ℕ}, u ∈ bigSemigroup E → u ≠ 0 →
      v ∈ bigSemigroup E → v ≠ 0 → (¬ ∃ i < k, v = a + i • n) →
      u + v = a + j • n → upsilonProj P u = 0 → False := by
    intro u v huR hu0 hvR hv0 hv_not huv hu0_proj
    obtain ⟨m, hm⟩ := (mem_ray_iff_exists_nsmul hτ' u).mp
      ((upsilonProj_eq_zero_iff_mem_ray hτ' P (bigSemigroup_le_intCone E huR)).mp hu0_proj)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ hu0 (by simp [hm, h])
    rw [hm] at huv
    by_cases hmj : m ≤ j
    · refine hv_not ⟨j - m, by omega, add_left_cancel (a := m • n) ?_⟩
      calc m • n + v = a + j • n := huv
        _ = a + (m + (j - m)) • n := by rw [Nat.add_sub_of_le hmj]
        _ = m • n + (a + (j - m) • n) := by rw [add_nsmul]; abel
    · have ha_eq : v + (m - j) • n = a := add_right_cancel (b := j • n) (by
        calc v + (m - j) • n + j • n = v + m • n := by
              rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel (by omega : j ≤ m)]
          _ = a + j • n := (add_comm _ _).trans huv)
      have hva := ha_msg.2.2 v hvR hv0
        (leMonoid_iff.mpr ⟨(m - j) • n, (bigSemigroup E).nsmul_mem hnR _, ha_eq⟩)
      exact nsmul_ne_zero_of_ne_zero (Nat.sub_ne_zero_of_lt (not_le.mp hmj)) (rayGen_ne_zero hτ')
        (add_left_cancel (a := a) (by simpa [hva] using ha_eq))
  rcases hzero with hx_proj | hy_proj
  · exact hcontra hxR hx0 hyR hy0 hy_not hxy hx_proj
  · exact hcontra hyR hy0 hxR hx0 hx_not ((add_comm y x).trans hxy) hy_proj

/-- The intermediate submonoid $R(E) \setminus \{a, a + n, \ldots, a + (k - 1) n\}$. -/
noncomputable def rayShiftRemove (k : ℕ) : AddSubmonoid (Fin p → ℕ) where
  carrier := {x ∈ bigSemigroup E | ¬ ∃ j < k, x = a + j • rayGen E τ'}
  zero_mem' := ⟨(bigSemigroup E).zero_mem, fun ⟨_, _, h0⟩ ↦
    (mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1).2.1
      (funext fun t ↦ (Nat.add_eq_zero_iff.mp (congrFun h0.symm t)).1)⟩
  add_mem' := by
    rintro x y ⟨hxR, hx_not⟩ ⟨hyR, hy_not⟩
    refine ⟨(bigSemigroup E).add_mem hxR hyR, fun ⟨j, hj_lt, hxy_eq⟩ ↦ ?_⟩
    by_cases hx0 : x = 0; · exact hy_not ⟨j, hj_lt, by simpa [hx0] using hxy_eq⟩
    by_cases hy0 : y = 0; · exact hx_not ⟨j, hj_lt, by simpa [hy0] using hxy_eq⟩
    exact not_add_eq_shift_of_rayShiftRemove hE hrays hτ' P ha hspec hj_lt.le
      hxR hx0 hx_not hyR hy0 hy_not hxy_eq

theorem rayShiftRemove_def (k : ℕ) :
    (rayShiftRemove hE hrays hτ' P ha hspec k : Set (Fin p → ℕ)) =
      {x ∈ bigSemigroup E | ¬ ∃ j < k, x = a + j • rayGen E τ'} := by rw [rayShiftRemove]; rfl

lemma mem_rayShiftRemove_iff {k : ℕ} {x : Fin p → ℕ} :
    x ∈ rayShiftRemove hE hrays hτ' P ha hspec k ↔
      x ∈ bigSemigroup E ∧ ¬ ∃ j < k, x = a + j • rayGen E τ' := by
  rw [← SetLike.mem_coe, rayShiftRemove_def]; exact Set.mem_sep_iff

theorem shift_mem_msgSet_rayShiftRemove (k : ℕ) :
    a + k • rayGen E τ' ∈ msgSet (rayShiftRemove hE hrays hτ' P ha hspec k) := by
  let n := rayGen E τ'; have ha_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
  have hnR : n ∈ bigSemigroup E := closure_le_bigSemigroup E
    (AddSubmonoid.subset_closure (rayGen_mem_E_of_ray_complete hE hrays hτ'))
  have hmemS : a + k • n ∈ rayShiftRemove hE hrays hτ' P ha hspec k := by
    rw [mem_rayShiftRemove_iff]
    exact ⟨(bigSemigroup E).add_mem ha_msg.1 ((bigSemigroup E).nsmul_mem hnR k),
      fun ⟨j, hj, heq⟩ ↦ (by omega : k ≠ j)
        (nsmul_right_injective (rayGen_ne_zero hτ') (add_left_cancel (a := a) heq))⟩
  have hne0 : a + k • n ≠ 0 := fun h0 ↦
    ha_msg.2.1 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun h0 i)).1)
  rw [mem_msgSet_iff]; refine ⟨hmemS, hne0, fun x hxS hx0 hxle ↦ ?_⟩
  obtain ⟨y, hyS, hxy⟩ := leMonoid_iff.mp hxle
  by_cases hy0 : y = 0; · simpa [hy0] using hxy
  rw [mem_rayShiftRemove_iff] at hxS hyS
  exact (not_add_eq_shift_of_rayShiftRemove hE hrays hτ' P ha hspec le_rfl
    hxS.1 hx0 hxS.2 hyS.1 hy0 hyS.2 hxy).elim

/-- The semigroup $T = R(E) \setminus \{a, a + n, \ldots, a + \tilde{g} n\}$ of Proposition
`\ref{AconLineaMinimal}`. -/
noncomputable def lineDeformSemigroup (gtilde : ℕ) : AddSubmonoid (Fin p → ℕ) :=
  rayShiftRemove hE hrays hτ' P ha hspec (gtilde + 1)

theorem lineDeformSemigroup_def (gtilde : ℕ) :
    (lineDeformSemigroup hE hrays hτ' P ha hspec gtilde : Set (Fin p → ℕ)) =
      {x ∈ bigSemigroup E | ¬ ∃ i ≤ gtilde, x = a + i • rayGen E τ'} := by
  rw [lineDeformSemigroup, rayShiftRemove_def]; ext x; simp

theorem mem_lineDeformSemigroup_iff {gtilde : ℕ} {x : Fin p → ℕ} :
    x ∈ lineDeformSemigroup hE hrays hτ' P ha hspec gtilde ↔
      x ∈ bigSemigroup E ∧ ¬ ∃ i ≤ gtilde, x = a + i • rayGen E τ' := by
  rw [← SetLike.mem_coe, lineDeformSemigroup_def]; exact Set.mem_sep_iff

/-- **Proposition `\ref{AconLineaMinimal}` (with Erratum #2 repaired genus formula)**:
$T = R(E) \setminus \{a, a + n, \ldots, a + \tilde{g} n\} \in \mathcal{ST}(E)$ has genus
$\mathrm{g}(T) = \tilde{g} + 1 + \mathrm{g}(R(E))$, and each $a + i n$ ($1 \le i \le \tilde{g}$)
is a minimal generator of $R(E) \setminus \{a, \ldots, a + (i - 1) n\}$. -/
theorem prop_lineDeformSemigroup (gtilde : ℕ) :
    let T := lineDeformSemigroup hE hrays hτ' P ha hspec gtilde
    T ∈ ST E ∧ genus T = gtilde + 1 + genus (bigSemigroup E) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ gtilde →
        a + i • rayGen E τ' ∈ msgSet (rayShiftRemove hE hrays hτ' P ha hspec i) := by
  classical
  intro T; let n := rayGen E τ'
  have ha_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha).1
  have hnE := rayGen_mem_E_of_ray_complete hE hrays hτ'
  have hnR : n ∈ bigSemigroup E := closure_le_bigSemigroup E (AddSubmonoid.subset_closure hnE)
  have hn0 := rayGen_ne_zero hτ'; have hn_cone := rayGen_mem_intCone hτ'
  obtain ⟨z, hz_gap, ha_eq⟩ := extraGen_eq_rayGen_add_gap hE hrays hτ' P ha hspec
  have hz_cone : z ∈ intCone E := intCone_bigSemigroup (E := E) ▸ (mem_gaps_iff.mp hz_gap).1
  have hz0 : z ≠ 0 := fun hz0 ↦ (mem_gaps_iff.mp hz_gap).2 (hz0 ▸ (bigSemigroup E).zero_mem)
  have hT_le : T ≤ bigSemigroup E := fun _ hx ↦
    (mem_lineDeformSemigroup_iff hE hrays hτ' P ha hspec).mp hx |>.1
  have hE_sub : E ⊆ (T : Set (Fin p → ℕ)) := fun e heE ↦ by
    change e ∈ T; rw [mem_lineDeformSemigroup_iff]
    refine ⟨closure_le_bigSemigroup E (AddSubmonoid.subset_closure heE), fun ⟨i, _, hei⟩ ↦ ?_⟩
    have hne := (isIncomparable_iff.mp hE).2.2 n hnE e heE (leMonoid_iff.mpr
      ⟨z + i • n, (intCone E).add_mem hz_cone ((intCone E).nsmul_mem hn_cone i),
        by rw [hei, ha_eq, add_assoc]⟩)
    have hzero : z + i • n = 0 := add_left_cancel (a := n)
      (by rw [← add_assoc, ← ha_eq, ← hei, hne, add_zero])
    exact hz0 (funext fun t ↦ (Nat.add_eq_zero_iff.mp (congrFun hzero t)).1)
  let remFin : Finset (Fin p → ℕ) := (Finset.range (gtilde + 1)).image (fun i ↦ a + i • n)
  have hsdiff_eq : (bigSemigroup E : Set (Fin p → ℕ)) \ (T : Set (Fin p → ℕ)) =
      (remFin : Set (Fin p → ℕ)) := by
    ext x; simp only [Set.mem_sdiff, SetLike.mem_coe, Finset.mem_image, Finset.mem_range, remFin]
    refine ⟨fun ⟨hxR, hxT⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ ⟨(bigSemigroup E).add_mem ha_msg.1
      ((bigSemigroup E).nsmul_mem hnR i), fun h ↦
        ((mem_lineDeformSemigroup_iff hE hrays hτ' P ha hspec).mp h).2 ⟨i, by omega, rfl⟩⟩⟩
    have hnot := mt (mem_lineDeformSemigroup_iff hE hrays hτ' P ha hspec).mpr hxT
    push Not at hnot; obtain ⟨i, hi, rfl⟩ := hnot hxR; exact ⟨i, by omega, rfl⟩
  have hgaps_T : gaps T = gaps (bigSemigroup E) ∪ (remFin : Set (Fin p → ℕ)) := by
    rw [← hsdiff_eq]; ext x
    simp only [Set.mem_union, mem_gaps_iff,
      (multSet_eq_of_subset_le_bigSemigroup hE hE_sub hT_le).1, intCone_bigSemigroup,
      Set.mem_sdiff, SetLike.mem_coe]
    exact ⟨fun ⟨hxC, hxT⟩ ↦ if hxR : x ∈ bigSemigroup E then Or.inr ⟨hxR, hxT⟩
      else Or.inl ⟨hxC, hxR⟩, fun h ↦ h.elim (fun ⟨hxC, hxR⟩ ↦ ⟨hxC, fun hxT ↦ hxR (hT_le hxT)⟩)
      (fun ⟨hxR, hxT⟩ ↦ ⟨bigSemigroup_le_intCone E hxR, hxT⟩)⟩
  have hdisj : Disjoint (gaps (bigSemigroup E)) (remFin : Set (Fin p → ℕ)) := by
    rw [← hsdiff_eq, Set.disjoint_left]; exact fun _ hx1 hx2 ↦ (mem_gaps_iff.mp hx1).2 hx2.1
  have hfin_big := (isCSemigroup_iff.mp (isCSemigroup_bigSemigroup (isIncomparable_iff.mp hE).1)).2
  obtain ⟨_, hT_mult, hT_CS⟩ := csemigroup_mult_of_le_bigSemigroup hE hT_le hE_sub
    (hgaps_T ▸ hfin_big.union remFin.finite_toSet)
  have hT_strong : IsStrong T := by
    rw [isStrong_iff]; intro x hxT hx0 y hyT hy0 hxy; rw [hT_mult]
    obtain ⟨e, he_mult, hex⟩ :=
      (isStrong_iff.mp (isStrong_bigSemigroup hE)) x (hT_le hxT) hx0 y (hT_le hyT) hy0 hxy
    rw [multSet_bigSemigroup hE] at he_mult; obtain ⟨c, hcR, hsum⟩ := leMonoid_iff.mp hex
    by_cases hcT : c ∈ T; · exact ⟨e, he_mult, leMonoid_iff.mpr ⟨c, hcT, hsum⟩⟩
    have hc_rem : c ∈ remFin := by rw [← Finset.mem_coe, ← hsdiff_eq]; exact ⟨hcR, hcT⟩
    obtain ⟨i, hi_lt, rfl⟩ := Finset.mem_image.mp hc_rem; rw [Finset.mem_range] at hi_lt
    by_cases hen : e = n
    · subst hen
      have hmsg := mem_msgSet_iff.mp
        (shift_mem_msgSet_rayShiftRemove hE hrays hτ' P ha hspec (i + 1))
      have hsub : T ≤ rayShiftRemove hE hrays hτ' P ha hspec (i + 1) := fun w hw ↦ by
        rw [mem_lineDeformSemigroup_iff] at hw; rw [mem_rayShiftRemove_iff]
        exact ⟨hw.1, fun ⟨j, hj, hwj⟩ ↦ hw.2 ⟨j, by omega, hwj⟩⟩
      have hxy_next : x + y = a + (i + 1) • n := by
        calc x + y = n + (a + i • n) := hsum.symm
          _ = a + (i • n + 1 • n) := by rw [one_smul]; abel
          _ = a + (i + 1) • n := by rw [← add_nsmul]
      have hx_eq := hmsg.2.2 x (hsub hxT) hx0 (leMonoid_iff.mpr ⟨y, hsub hyT, hxy_next⟩)
      dsimp only [n] at hxy_next; rw [hx_eq] at hxy_next
      exact (hy0 (add_left_cancel (hxy_next.trans (add_zero _).symm))).elim
    · let c' := z + e + i • n
      have hc'R : c' ∈ bigSemigroup E := by
        rw [show c' = e + (z + i • n) by dsimp only [c']; abel]
        exact bigSemigroup_add_intCone
          (closure_le_bigSemigroup E (AddSubmonoid.subset_closure he_mult))
          ((isIncomparable_iff.mp hE).2.1 e he_mult)
          ((intCone E).add_mem hz_cone ((intCone E).nsmul_mem hn_cone i))
      have hc'T : c' ∈ T := by
        rw [mem_lineDeformSemigroup_iff]; refine ⟨hc'R, fun ⟨j, _, hj_eq⟩ ↦ ?_⟩
        have hcanc : e + i • n = n + j • n := add_left_cancel (a := z) (by
          calc z + (e + i • n) = a + j • n := by rw [← hj_eq]; dsimp only [c']; abel
            _ = z + (n + j • n) := by rw [ha_eq]; abel)
        by_cases hij : i ≤ j
        · exact hen ((isIncomparable_iff.mp hE).2.2 n hnE e he_mult (leMonoid_iff.mpr
            ⟨(j - i) • n, (intCone E).nsmul_mem hn_cone _, add_right_cancel (b := i • n)
              (by rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel hij, hcanc])⟩)).symm
        · exact hen ((isIncomparable_iff.mp hE).2.2 e he_mult n hnE (leMonoid_iff.mpr
            ⟨(i - j) • n, (intCone E).nsmul_mem hn_cone _, add_right_cancel (b := j • n)
              (by rw [add_assoc, ← add_nsmul, Nat.sub_add_cancel (by omega : j ≤ i), hcanc])⟩))
      refine ⟨n, hnE, leMonoid_iff.mpr ⟨c', hc'T, ?_⟩⟩
      calc n + c' = (n + z) + e + i • n := by dsimp only [c']; abel
        _ = e + (a + i • n) := by rw [← ha_eq]; abel
        _ = x + y := hsum
  have hcard_rem : (remFin : Set (Fin p → ℕ)).ncard = gtilde + 1 := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
      (fun _ _ hij ↦ nsmul_right_injective hn0 (add_left_cancel (a := a) hij)), Finset.card_range]
  have hgenus : genus T = gtilde + 1 + genus (bigSemigroup E) := by
    rw [genus_def, hgaps_T, Set.ncard_union_eq hdisj hfin_big remFin.finite_toSet,
      hcard_rem, ← genus_def, add_comm]
  exact ⟨mem_ST_iff.mpr ⟨hT_CS, hT_strong, hT_mult⟩, hgenus,
    fun i _ _ ↦ shift_mem_msgSet_rayShiftRemove hE hrays hτ' P ha hspec i⟩

end LineDeform

end SpecialLinesAndLineDeformation

/-! ### Finiteness Equivalence Theorem -/

section FinitenessTheorem

/-- The family $S_m = \langle E \rangle \cup \{x \in R(E) \mid |x| \ge m\}$. -/
noncomputable def cutoffSemigroup {p : ℕ} (E : Set (Fin p → ℕ)) (m : ℕ) :
    AddSubmonoid (Fin p → ℕ) where
  carrier := {x : Fin p → ℕ | x ∈ AddSubmonoid.closure E ∨ (x ∈ bigSemigroup E ∧ m ≤ coordSum x)}
  zero_mem' := Or.inl (AddSubmonoid.zero_mem _)
  add_mem' := by
    rintro x y (hx | ⟨hxR, _⟩) (hy | ⟨hyR, _⟩)
    · exact Or.inl ((AddSubmonoid.closure E).add_mem hx hy)
    · exact Or.inr ⟨(bigSemigroup E).add_mem (closure_le_bigSemigroup E hx) hyR,
        by rw [coordSum_add]; omega⟩
    · exact Or.inr ⟨(bigSemigroup E).add_mem hxR (closure_le_bigSemigroup E hy),
        by rw [coordSum_add]; omega⟩
    · exact Or.inr ⟨(bigSemigroup E).add_mem hxR hyR, by rw [coordSum_add]; omega⟩

theorem cutoffSemigroup_def {p : ℕ} (E : Set (Fin p → ℕ)) (m : ℕ) :
    (cutoffSemigroup E m : Set (Fin p → ℕ)) =
      {x : Fin p → ℕ | x ∈ AddSubmonoid.closure E ∨ (x ∈ bigSemigroup E ∧ m ≤ coordSum x)} := by
  rw [cutoffSemigroup]; rfl

lemma mem_cutoffSemigroup_iff {p : ℕ} {E : Set (Fin p → ℕ)} {m : ℕ} {x : Fin p → ℕ} :
    x ∈ cutoffSemigroup E m ↔
      x ∈ AddSubmonoid.closure E ∨ (x ∈ bigSemigroup E ∧ m ≤ coordSum x) := by
  rw [← SetLike.mem_coe, cutoffSemigroup_def, Set.mem_ofPred_eq]

theorem cutoffSemigroup_le_bigSemigroup {p : ℕ} (E : Set (Fin p → ℕ)) (m : ℕ) :
    cutoffSemigroup E m ≤ bigSemigroup E := fun _ hx ↦
  (mem_cutoffSemigroup_iff.mp hx).elim (fun h ↦ closure_le_bigSemigroup E h) (fun h ↦ h.1)

theorem closure_le_cutoffSemigroup {p : ℕ} (E : Set (Fin p → ℕ)) (m : ℕ) :
    AddSubmonoid.closure E ≤ cutoffSemigroup E m := fun _ hx ↦
  mem_cutoffSemigroup_iff.mpr (Or.inl hx)

theorem fg_cutoffSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) (m : ℕ) :
    (cutoffSemigroup E m).FG := by
  refine fg_of_le_of_finite_sdiff (cutoffSemigroup_le_bigSemigroup E m) (fg_bigSemigroup hE) ?_
  refine (finite_coordSum_le p m).subset fun x ⟨hxR, hxS⟩ ↦ ?_
  by_contra hm; rw [Set.mem_ofPred_eq] at hm
  exact hxS (mem_cutoffSemigroup_iff.mpr (Or.inr ⟨hxR, by omega⟩))

theorem multSet_cutoffSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) (m : ℕ) :
    multSet (cutoffSemigroup E m) = E :=
  (multSet_eq_of_subset_le_bigSemigroup hE
    (AddSubmonoid.subset_closure.trans
      (SetLike.coe_subset_coe.mpr (closure_le_cutoffSemigroup E m)))
    (cutoffSemigroup_le_bigSemigroup E m)).2

private lemma exists_mem_add_closure_of_ne_zero_local {p : ℕ} {L : Set (Fin p → ℕ)}
    {x : Fin p → ℕ} (hx : x ∈ AddSubmonoid.closure L) (hx0 : x ≠ 0) :
    ∃ l ∈ L, ∃ c ∈ AddSubmonoid.closure L, l + c = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, AddSubmonoid.zero_mem _, add_zero y⟩
  | zero => exact (hx0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0; · subst ha0; rw [zero_add] at hx0 ⊢; exact ihb hx0
    obtain ⟨l, hlL, c, hc, hlc⟩ := iha ha0
    exact ⟨l, hlL, c + b, AddSubmonoid.add_mem _ hc hb, by rw [← add_assoc, hlc]⟩

theorem isStrong_cutoffSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E)
    {m : ℕ} (hm : (isIncomparable_iff.mp hE).1.toFinset.sup coordSum ≤ m) :
    IsStrong (cutoffSemigroup E m) := by
  rw [isStrong_iff]; intro x hx hx0 y hy hy0 _; rw [multSet_cutoffSemigroup hE m]
  rcases mem_cutoffSemigroup_iff.mp hx with hx_cl | ⟨hxR, _⟩
  · obtain ⟨e, heE, c, hc_cl, hec⟩ := exists_mem_add_closure_of_ne_zero_local hx_cl hx0
    exact ⟨e, heE, leMonoid_iff.mpr ⟨c + y,
      (cutoffSemigroup E m).add_mem (closure_le_cutoffSemigroup E m hc_cl) hy,
      by rw [← add_assoc, hec]⟩⟩
  · rcases mem_cutoffSemigroup_iff.mp hy with hy_cl | ⟨hyR, _⟩
    · obtain ⟨e, heE, c, hc_cl, hec⟩ := exists_mem_add_closure_of_ne_zero_local hy_cl hy0
      exact ⟨e, heE, leMonoid_iff.mpr ⟨x + c,
        (cutoffSemigroup E m).add_mem hx (closure_le_cutoffSemigroup E m hc_cl),
        by rw [add_left_comm, hec]⟩⟩
    · rw [mem_bigSemigroup_iff] at hxR hyR
      rcases hxR with rfl | ⟨e₁, he₁, x', hx'_cone, rfl⟩; · exact (hx0 rfl).elim
      rcases hyR with rfl | ⟨e₂, he₂, y', hy'_cone, rfl⟩; · exact (hy0 rfl).elim
      let w : Fin p → ℕ := e₂ + (x' + y')
      have he₁_le : coordSum e₁ ≤ m :=
        (Finset.le_sup (f := coordSum) ((isIncomparable_iff.mp hE).1.mem_toFinset.mpr he₁)).trans hm
      have hwm : m ≤ coordSum w := by
        have hsum_w : coordSum e₁ + coordSum w = coordSum (e₁ + x') + coordSum (e₂ + y') := by
          dsimp only [w]; simp only [coordSum_add]; omega
        omega
      refine ⟨e₁, he₁, leMonoid_iff.mpr ⟨w, mem_cutoffSemigroup_iff.mpr (Or.inr ⟨by
        rw [mem_bigSemigroup_iff]
        exact Or.inr ⟨e₂, he₂, x' + y', (intCone E).add_mem hx'_cone hy'_cone, rfl⟩, hwm⟩), ?_⟩⟩
      dsimp only [w]; abel

/-- **Finiteness Theorem (`Strong_arXiv.tex`, L420–433)**:
for an incomparable set `E`, the following are equivalent:
(a) $\langle E \rangle$ is a $\mathcal{C}$-semigroup;
(b) finitely many affine semigroups have set of multiplicities `E`;
(c) finitely many strong affine semigroups have set of multiplicities `E`. -/
theorem tfae_finite_semigroups_of_multSet {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) :
    List.TFAE [
      IsCSemigroup (AddSubmonoid.closure E),
      {S : AddSubmonoid (Fin p → ℕ) | S.FG ∧ multSet S = E}.Finite,
      {S : AddSubmonoid (Fin p → ℕ) | S.FG ∧ IsStrong S ∧ multSet S = E}.Finite
    ] := by
  classical
  tfae_have 1 → 2 := by
    intro hC
    have hfin_gaps : (gaps (AddSubmonoid.closure E)).Finite := (isCSemigroup_iff.mp hC).2
    let G := hfin_gaps.toFinset
    let f : AddSubmonoid (Fin p → ℕ) → Finset (Fin p → ℕ) := fun S ↦ G.filter (· ∈ S)
    have himg : (f '' {S : AddSubmonoid (Fin p → ℕ) | S.FG ∧ multSet S = E}).Finite :=
      G.powerset.finite_toSet.subset fun _ ⟨_, _, h⟩ ↦
        h ▸ Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    have hle : ∀ {A B : AddSubmonoid (Fin p → ℕ)}, A.FG → multSet A = E →
        B.FG → multSet B = E → f A = f B → A ≤ B := by
      intro A B hA_fg hA_m _ hB_m hfeq x hx
      by_cases hxcl : x ∈ AddSubmonoid.closure E
      · exact AddSubmonoid.closure_le.mpr (hB_m ▸ multSet_subset B) hxcl
      · have hleA := (le_bigSemigroup_of_multSet_eq hA_fg hA_m).trans (bigSemigroup_le_intCone E)
        have hxf : x ∈ f A := Finset.mem_filter.mpr
          ⟨hfin_gaps.mem_toFinset.mpr (mem_gaps_iff.mpr ⟨intCone_closure E ▸ hleA hx, hxcl⟩), hx⟩
        exact (Finset.mem_filter.mp (hfeq ▸ hxf)).2
    exact himg.of_finite_image fun S₁ ⟨h1_fg, h1_m⟩ S₂ ⟨h2_fg, h2_m⟩ hfeq ↦
      le_antisymm (hle h1_fg h1_m h2_fg h2_m hfeq) (hle h2_fg h2_m h1_fg h1_m hfeq.symm)
  tfae_have 2 → 3 := fun hfin ↦ hfin.subset fun _ ⟨hfg, _, hmult⟩ ↦ ⟨hfg, hmult⟩
  tfae_have 3 → 1 := by
    intro hfin; by_contra hnot
    have hEfin := (isIncomparable_iff.mp hE).1
    have hcl_fg : (AddSubmonoid.closure E).FG :=
      AddSubmonoid.isAddFG_iff.mpr ⟨hEfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
    have hinf_R : ((bigSemigroup E : Set (Fin p → ℕ)) \
        (AddSubmonoid.closure E : Set (Fin p → ℕ))).Infinite := fun hfin_R ↦ hnot <|
      isCSemigroup_iff.mpr ⟨hcl_fg, ((finite_intCone_sdiff_bigSemigroup hEfin).union hfin_R).subset
        fun x hx ↦ by
          rw [mem_gaps_iff, intCone_closure] at hx
          exact if hxR : x ∈ bigSemigroup E then Or.inr ⟨hxR, hx.2⟩ else Or.inl ⟨hx.1, hxR⟩⟩
    let M : ℕ := hEfin.toFinset.sup coordSum
    have hstep : ∀ k : ℕ, ∃ x ∈ (bigSemigroup E : Set (Fin p → ℕ)) \
        (AddSubmonoid.closure E : Set (Fin p → ℕ)), k ≤ coordSum x := fun k ↦ by
      by_contra hno; push Not at hno
      exact hinf_R ((finite_coordSum_le p k).subset fun x hx ↦ (hno x hx).le)
    let mseq : ℕ → ℕ := Nat.rec M fun _ m ↦ coordSum (Classical.choose (hstep m)) + 1
    let xseq : ℕ → Fin p → ℕ := fun k ↦ Classical.choose (hstep (mseq k))
    have hxseq : ∀ k, xseq k ∈ (bigSemigroup E : Set (Fin p → ℕ)) \
        (AddSubmonoid.closure E : Set (Fin p → ℕ)) ∧ mseq k ≤ coordSum (xseq k) := fun k ↦
      Classical.choose_spec (hstep (mseq k))
    have hm_strict : StrictMono mseq := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_succ_of_le (hxseq k).2
    have hm_ge : ∀ k, M ≤ mseq k := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hm_strict (Nat.lt_succ_self k)).le
    have hinj : Injective (fun k ↦ cutoffSemigroup E (mseq k)) := fun i j hij ↦ by
      by_contra hne; dsimp only at hij
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
      have hxin : xseq i ∈ cutoffSemigroup E (mseq i) :=
        mem_cutoffSemigroup_iff.mpr (Or.inr ⟨(hxseq i).1.1, (hxseq i).2⟩)
      have hx_lt : coordSum (xseq i) < mseq j :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hm_strict.monotone (Nat.succ_le_of_lt hlt))
      have hxout : xseq i ∉ cutoffSemigroup E (mseq j) := fun hmem ↦
        (mem_cutoffSemigroup_iff.mp hmem).elim (hxseq i).1.2 (fun h ↦ by omega)
      exact hxout (hij ▸ hxin)
    exact (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.mpr fun k ↦
      ⟨fg_cutoffSemigroup hEfin (mseq k), isStrong_cutoffSemigroup hE (hm_ge k),
        multSet_cutoffSemigroup hE (mseq k)⟩))
  tfae_finish

end FinitenessTheorem

end Papers.arxiv_2606_28420
