module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2606_20473.FlipGroupoid

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rational Matrix Representation of the Flip Groupoid $\overset{abc}{\mathcal{G}}^4_{n+3}$

Formalization of Section 2.2 (`main-en.tex` L306--373, Equations `eq:operator-1`--`eq:operator-3`,
`equation:matrix_n_2`, Remark `rem:dots_algo`, Equation `eq:h`, and Theorem 2.2) of
`main-en.tex` (`arXiv:2606.20473`):

1. **Ambient flip linear operators and quadrilateral-indexing invariance** (`rationalQuadOp`,
   `rationalQuadOp_rot`, `rationalSingleFlipOp`, `pentagonCycle_active_and_disjoint`).
2. **Lexicographic-basis $(2n + 1) \times (2n + 1)$ matrices and $\mathrm{GL}_{2n+1}$ units**
   (`matOfAmbientOp`, `matOfAmbientOp_comp`, `rationalFlipMatrix`, `rationalFlipGL`).
3. **Theorem 2.2 (`rationalRepFunctor` / `rationalFieldRepFunctor`)**: groupoid homomorphism
   $f_{n+3} : \overset{abc}{\mathcal{G}}^4_{n+3} \to \mathrm{GL}_{2n+1}(\mathbb{Q})$ (and over any
   field $K$ with injective parameters $\zeta : \mathrm{Fin}(n+3) \to K$), together with the
   reversed matrix product formula (`eq:h`, `rationalRepFunctor_ofWord_val`).

## Source correspondence

- `main-en.tex` Section 2.2 (`L306--373`).

## Formalization Notes

In `main-en.tex:362,365`, the word evaluation formula
$f_{n+3}(g_1 \cdots g_m) = A_m \cdots A_1$ reverses multiplication order relative to standard
left-to-right matrix multiplication `*` (`rationalWordMatrixProduct`), which in `CategoryTheory`
corresponds precisely to a covariant functor into `SingleObj (Matrix.GeneralLinearGroup ... K)`
since composition `A ≫ B` in `SingleObj G` is defined as `B * A`.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory EuclideanGeometry Matrix

/-! ### 1. Ambient Linear Flip Infrastructure and Pentagon/Square Support Disjointness -/

/-- Explicit cyclic-equality characterization for `OrientedTriangle.mk`. -/
@[simp] theorem orientedTriangle_mk_eq_mk_iff {V : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    (h1 : a₁ ≠ b₁) (h2 : b₁ ≠ c₁) (h3 : c₁ ≠ a₁)
    (h4 : a₂ ≠ b₂) (h5 : b₂ ≠ c₂) (h6 : c₂ ≠ a₂) :
    OrientedTriangle.mk a₁ b₁ c₁ h1 h2 h3 = OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6 ↔
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
      (a₁ = b₂ ∧ b₁ = c₂ ∧ c₁ = a₂) ∨
      (a₁ = c₂ ∧ b₁ = a₂ ∧ c₁ = b₂) := by
  constructor
  · intro h
    have hd1 : (OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6).hasDirectedEdge a₁ b₁ :=
      h ▸ (OrientedTriangle.hasDirectedEdge_mk a₁ b₁ c₁ h1 h2 h3 a₁ b₁).mpr (Or.inl ⟨rfl, rfl⟩)
    have hd2 : (OrientedTriangle.mk a₂ b₂ c₂ h4 h5 h6).hasDirectedEdge b₁ c₁ :=
      h ▸ (OrientedTriangle.hasDirectedEdge_mk a₁ b₁ c₁ h1 h2 h3 b₁ c₁).mpr
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [OrientedTriangle.hasDirectedEdge_mk] at hd1 hd2
    rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hd2 with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact (OrientedTriangle.mk_cyclic _ _ _ _ _ _).symm
    · exact OrientedTriangle.mk_cyclic _ _ _ _ _ _

/-- Basis indicator function `OrientedTriangle (Fin m) → R` at a single triangle `t₀`. -/
@[expose] def triBasisInd {m : ℕ} (R : Type*) [Zero R] [One R]
    (t₀ : OrientedTriangle (Fin m)) : OrientedTriangle (Fin m) → R :=
  fun t ↦ if t = t₀ then 1 else 0

theorem triBasisInd_def {m : ℕ} (R : Type*) [Zero R] [One R]
    (t₀ : OrientedTriangle (Fin m)) :
    triBasisInd R t₀ = fun t ↦ if t = t₀ then 1 else 0 := rfl

/-- Extract the `(2n + 1) × (2n + 1)` matrix of an operator on `OrientedTriangle (Fin (n + 3)) → R`
with respect to the lexicographic bases `triBasisEquiv H₁` and `triBasisEquiv H₂`. -/
@[expose] noncomputable def matOfAmbientOp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {R : Type*}
    [Zero R] [One R] (H₁ H₂ : FlipTriangulation n outer)
    (L : (OrientedTriangle (Fin (n + 3)) → R) → (OrientedTriangle (Fin (n + 3)) → R)) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  fun r c ↦ L (triBasisInd R (triBasisEquiv H₁ c).1) (triBasisEquiv H₂ r).1

theorem matOfAmbientOp_def {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {R : Type*}
    [Zero R] [One R] (H₁ H₂ : FlipTriangulation n outer)
    (L : (OrientedTriangle (Fin (n + 3)) → R) → (OrientedTriangle (Fin (n + 3)) → R)) :
    matOfAmbientOp H₁ H₂ L =
      fun r c ↦ L (triBasisInd R (triBasisEquiv H₁ c).1) (triBasisEquiv H₂ r).1 := rfl

theorem matOfAmbientOp_id_of_eq_on {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {R : Type*}
    [Semiring R] (H : FlipTriangulation n outer)
    (L : (OrientedTriangle (Fin (n + 3)) → R) → (OrientedTriangle (Fin (n + 3)) → R))
    (hL : ∀ f : OrientedTriangle (Fin (n + 3)) → R,
      (∀ t ∉ H.tri.tris, f t = 0) → ∀ t ∈ H.tri.tris, L f t = f t) :
    matOfAmbientOp H H L = 1 := by
  ext r c
  have hsupp : ∀ t ∉ H.tri.tris, triBasisInd R (triBasisEquiv H c).1 t = 0 := fun t ht ↦ by
    simp only [triBasisInd]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (triBasisEquiv H c).2) ht
  change L (triBasisInd R (triBasisEquiv H c).1) (triBasisEquiv H r).1 =
    (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) r c
  rw [hL _ hsupp _ (triBasisEquiv H r).2]
  simp only [triBasisInd, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : (triBasisEquiv H r).1 ≠ (triBasisEquiv H c).1 := fun h ↦
      hrc ((triBasisEquiv H).injective (Subtype.ext h))
    simp [hrc, hne]

theorem matOfAmbientOp_comp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {R : Type*}
    [CommSemiring R] (H₁ H₂ H₃ : FlipTriangulation n outer)
    (L₁ L₂ : (OrientedTriangle (Fin (n + 3)) → R) →ₗ[R] (OrientedTriangle (Fin (n + 3)) → R))
    (hsupp₁ : ∀ f : OrientedTriangle (Fin (n + 3)) → R,
      (∀ t ∉ H₁.tri.tris, f t = 0) → ∀ t ∉ H₂.tri.tris, L₁ f t = 0) :
    matOfAmbientOp H₂ H₃ L₂ * matOfAmbientOp H₁ H₂ L₁ =
      matOfAmbientOp H₁ H₃ (L₂.comp L₁) := by
  ext r c
  rw [Matrix.mul_apply]
  let g := L₁ (triBasisInd R (triBasisEquiv H₁ c).1)
  have hg_supp : ∀ t ∉ H₂.tri.tris, g t = 0 :=
    hsupp₁ _ fun t ht ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (triBasisEquiv H₁ c).2) ht
  have hg_decomp : g = ∑ k : Fin (2 * n + 1), g (triBasisEquiv H₂ k).1 •
      triBasisInd R (triBasisEquiv H₂ k).1 := by
    ext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, triBasisInd, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases ht : t ∈ H₂.tri.tris
    · let k₀ := (triBasisEquiv H₂).symm ⟨t, ht⟩
      have hk₀ : (triBasisEquiv H₂ k₀).1 = t :=
        congrArg Subtype.val ((triBasisEquiv H₂).apply_symm_apply ⟨t, ht⟩)
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne
        have hne_t : t ≠ (triBasisEquiv H₂ k).1 := fun h ↦
          hne ((triBasisEquiv H₂).injective (Subtype.ext (h.symm.trans hk₀.symm)))
        simp [hne_t]
      · intro habs; exact absurd (Finset.mem_univ k₀) habs
    · rw [hg_supp t ht, eq_comm]
      exact Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ (triBasisEquiv H₂ k).2) ht
  change ∑ k : Fin (2 * n + 1),
      L₂ (triBasisInd R (triBasisEquiv H₂ k).1) (triBasisEquiv H₃ r).1 *
        g (triBasisEquiv H₂ k).1 =
    L₂ g (triBasisEquiv H₃ r).1
  conv_rhs => rw [hg_decomp, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Pairwise distinctness of the four oriented triangles `(u,v,w), (u,w,z), (u,v,z), (v,w,z)` of a
flip quadrilateral. -/
theorem quad_four_tris_distinct {V : Type*} (u v w z : V)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    let t1 := OrientedTriangle.mk u v w huv hvw hwu
    let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
    let t1' := OrientedTriangle.mk u v z huv hvz hzu
    let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
    t1 ≠ t2 ∧ t1 ≠ t1' ∧ t1 ≠ t2' ∧ t2 ≠ t1' ∧ t2 ≠ t2' ∧ t1' ≠ t2' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have hd : (OrientedTriangle.mk u w z hwu.symm hwz hzu).hasDirectedEdge u v :=
      h ▸ (by simp : (OrientedTriangle.mk u v w huv hvw hwu).hasDirectedEdge u v)
    simp [hwu.symm, hzu.symm, hvw] at hd
  · have hd : (OrientedTriangle.mk u v z huv hvz hzu).hasDirectedEdge v w :=
      h ▸ (by simp : (OrientedTriangle.mk u v w huv hvw hwu).hasDirectedEdge v w)
    simp [huv.symm, hwz, hvz] at hd
  · have hd : (OrientedTriangle.mk v w z hvw hwz hvz.symm).hasDirectedEdge u v :=
      h ▸ (by simp : (OrientedTriangle.mk u v w huv hvw hwu).hasDirectedEdge u v)
    simp [huv, hwu.symm, hzu.symm] at hd
  · have hd : (OrientedTriangle.mk u v z huv hvz hzu).hasDirectedEdge w z :=
      h ▸ (by simp : (OrientedTriangle.mk u w z hwu.symm hwz hzu).hasDirectedEdge w z)
    simp [hwu, hvw.symm, hwz] at hd
  · have hd : (OrientedTriangle.mk v w z hvw hwz hvz.symm).hasDirectedEdge u w :=
      h ▸ (by simp : (OrientedTriangle.mk u w z hwu.symm hwz hzu).hasDirectedEdge u w)
    simp [huv, hwu.symm, hzu.symm] at hd
  · have hd : (OrientedTriangle.mk v w z hvw hwz hvz.symm).hasDirectedEdge u v :=
      h ▸ (by simp : (OrientedTriangle.mk u v z huv hvz hzu).hasDirectedEdge u v)
    simp [huv, hwu.symm, hzu.symm] at hd

/-- If `IsFlipPair T₁ T₂ u v w z`, then the new diagonal `s(v, z)` is not in `T₁.edges`, and hence
neither `(u, v, z)` nor `(v, w, z)` belongs to `T₁.tris`. -/
theorem isFlipPair_notMem_edges_and_tris {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : StrictTriangulation V} {u v w z : V} (h : IsFlipPair T₁ T₂ u v w z) :
    s(v, z) ∉ T₁.edges := by
  have heq := h.symm.inter_edges_eq_erase
  rw [Finset.inter_comm] at heq
  intro hm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp h with ⟨_, _, _, _, _, _, -, -, -, ht1', -, -⟩
  have hm2 : s(v, z) ∈ T₂.edges := T₂.tri_edges_subset _ ht1' (by simp)
  have hm_inter : s(v, z) ∈ T₁.edges ∩ T₂.edges := Finset.mem_inter.mpr ⟨hm, hm2⟩
  rw [heq] at hm_inter
  exact (Finset.mem_erase.mp hm_inter).1 rfl

/-- Equality of oriented triangles pushed forward along an injective pentagon map
`v : Fin 5 → Fin m` reduces to equality on `OrientedTriangle (Fin 5)`. -/
theorem pentagon_mk_eq_iff {m : ℕ} {v : Fin 5 → Fin m} (hv : Function.Injective v)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 5}
    (hab1 : a₁ ≠ b₁) (hbc1 : b₁ ≠ c₁) (hca1 : c₁ ≠ a₁)
    (hab2 : a₂ ≠ b₂) (hbc2 : b₂ ≠ c₂) (hca2 : c₂ ≠ a₂) :
    OrientedTriangle.mk (v a₁) (v b₁) (v c₁) (hv.ne hab1) (hv.ne hbc1) (hv.ne hca1) =
      OrientedTriangle.mk (v a₂) (v b₂) (v c₂) (hv.ne hab2) (hv.ne hbc2) (hv.ne hca2) ↔
    OrientedTriangle.mk a₁ b₁ c₁ hab1 hbc1 hca1 =
      OrientedTriangle.mk a₂ b₂ c₂ hab2 hbc2 hca2 := by
  simp [hv.eq_iff]

/-- In any `IsPentagonCycle H v`, `(H 0).tri.tris` contains the three active triangles
`(v 0, v 1, v 2), (v 0, v 2, v 3), (v 0, v 3, v 4)`, and contains none of the other seven
counterclockwise pentagon triangles involved in the five flips. -/
theorem pentagonCycle_active_and_disjoint {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H : Fin 5 → FlipTriangulation n outer} {v : Fin 5 → Fin (n + 3)}
    (hp : IsPentagonCycle H v) :
    let hv := hp.1
    let mk5 (a b c : Fin 5) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :=
      OrientedTriangle.mk (v a) (v b) (v c) (hv.ne h1) (hv.ne h2) (hv.ne h3)
    mk5 0 1 2 (by decide) (by decide) (by decide) ∈ (H 0).tri.tris ∧
    mk5 0 2 3 (by decide) (by decide) (by decide) ∈ (H 0).tri.tris ∧
    mk5 0 3 4 (by decide) (by decide) (by decide) ∈ (H 0).tri.tris ∧
    ∀ s : Fin 5,
      let a := 3 * s; let b := 3 * s + 1; let c := 3 * s + 2; let d := 3 * s + 3
      ∀ t ∈ (H 0).tri.tris,
        t ∉ ({mk5 0 1 2 (by decide) (by decide) (by decide),
              mk5 0 2 3 (by decide) (by decide) (by decide),
              mk5 0 3 4 (by decide) (by decide) (by decide)} : Finset _) →
        t ≠ mk5 a b c (by fin_cases s <;> decide) (by fin_cases s <;> decide)
              (by fin_cases s <;> decide) ∧
        t ≠ mk5 a c d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
              (by fin_cases s <;> decide) ∧
        t ≠ mk5 a b d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
              (by fin_cases s <;> decide) ∧
        t ≠ mk5 b c d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
              (by fin_cases s <;> decide) := by
  intro hv mk5
  have hs0 : IsFlipPair (H 0).tri (H 1).tri (v 0) (v 1) (v 2) (v 3) := hp.2 0
  have hs1 : IsFlipPair (H 1).tri (H 2).tri (v 3) (v 4) (v 0) (v 1) := hp.2 1
  have hs4 : IsFlipPair (H 4).tri (H 0).tri (v 2) (v 3) (v 4) (v 0) := hp.2 4
  have hnot_13 : s(v 1, v 3) ∉ (H 0).tri.edges := isFlipPair_notMem_edges_and_tris hs0
  have hnot_24 : s(v 2, v 4) ∉ (H 0).tri.edges := by
    have he := hs4.inter_edges_eq_erase
    intro hm
    have hm4 : s(v 2, v 4) ∈ (H 4).tri.edges := by
      rcases (isFlipPair_iff _ _ _ _ _ _).mp hs4 with ⟨_, _, _, _, _, _, -, -, ht2, -⟩
      exact (H 4).tri.tri_edges_subset _ ht2 (by simp)
    have hmi : s(v 2, v 4) ∈ (H 4).tri.edges ∩ (H 0).tri.edges := Finset.mem_inter.mpr ⟨hm4, hm⟩
    rw [he] at hmi
    exact (Finset.mem_erase.mp hmi).1 rfl
  have hnot_14 : s(v 1, v 4) ∉ (H 0).tri.edges := by
    have hnot1 : s(v 4, v 1) ∉ (H 1).tri.edges := isFlipPair_notMem_edges_and_tris hs1
    have he0 := hs0.inter_edges_eq_erase
    intro hm0
    have hne_02 : s(v 1, v 4) ≠ s(v 0, v 2) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (by decide : (1 : Fin 5) ≠ 0) (hv h1)
      · exact (by decide : (1 : Fin 5) ≠ 2) (hv h1)
    have hmi : s(v 1, v 4) ∈ (H 0).tri.edges ∩ (H 1).tri.edges :=
      he0.symm ▸ Finset.mem_erase.mpr ⟨hne_02, hm0⟩
    exact hnot1 (Sym2.eq_swap ▸ (Finset.mem_inter.mp hmi).2)
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hs0 with
    ⟨_, _, _, _, _, _, -, ht0_1, ht0_2, -, -, hrest0⟩
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hs1 with
    ⟨_, _, _, _, _, _, -, ht1_1, -, -, -, -⟩
  have h034_in : mk5 0 3 4 (by decide) (by decide) (by decide) ∈ (H 0).tri.tris := by
    have h340_eq : mk5 3 4 0 (by decide) (by decide) (by decide) =
        mk5 0 3 4 (by decide) (by decide) (by decide) := by
      simp [mk5]
    have hm1 : mk5 0 3 4 (by decide) (by decide) (by decide) ∈ (H 1).tri.tris := h340_eq ▸ ht1_1
    have hne1 : mk5 0 3 4 (by decide) (by decide) (by decide) ≠
        mk5 0 1 3 (by decide) (by decide) (by decide) := by
      simp [mk5, hv.eq_iff]
    have hne2 : mk5 0 3 4 (by decide) (by decide) (by decide) ≠
        mk5 1 2 3 (by decide) (by decide) (by decide) := by
      simp [mk5, hv.eq_iff]
    have hm_er : mk5 0 3 4 (by decide) (by decide) (by decide) ∈
        (((H 1).tri.tris.erase _).erase _) :=
      Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hm1⟩⟩
    rw [← hrest0] at hm_er
    exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hm_er)
  refine ⟨ht0_1, ht0_2, h034_in, ?_⟩
  intro s a b c d t ht hnot_act
  have check_tri : ∀ (x y z : Fin 5) (hx : x ≠ y) (hy : y ≠ z) (hz : z ≠ x),
      (OrientedTriangle.mk x y z hx hy hz =
        OrientedTriangle.mk 0 1 2 (by decide) (by decide) (by decide) ∨
       OrientedTriangle.mk x y z hx hy hz =
        OrientedTriangle.mk 0 2 3 (by decide) (by decide) (by decide) ∨
       OrientedTriangle.mk x y z hx hy hz =
        OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide) ∨
       s(1, 3) ∈ (OrientedTriangle.mk x y z hx hy hz).edges ∨
       s(1, 4) ∈ (OrientedTriangle.mk x y z hx hy hz).edges ∨
       s(2, 4) ∈ (OrientedTriangle.mk x y z hx hy hz).edges) →
      t ≠ mk5 x y z hx hy hz := by
    intro x y z hx hy hz hcases heq
    subst heq
    rcases hcases with h1 | h2 | h3 | he13 | he14 | he24
    · have hm : mk5 x y z hx hy hz = mk5 0 1 2 (by decide) (by decide) (by decide) :=
        (pentagon_mk_eq_iff hv hx hy hz _ _ _).mpr h1
      exact hnot_act (by simp [hm])
    · have hm : mk5 x y z hx hy hz = mk5 0 2 3 (by decide) (by decide) (by decide) :=
        (pentagon_mk_eq_iff hv hx hy hz _ _ _).mpr h2
      exact hnot_act (by simp [hm])
    · have hm : mk5 x y z hx hy hz = mk5 0 3 4 (by decide) (by decide) (by decide) :=
        (pentagon_mk_eq_iff hv hx hy hz _ _ _).mpr h3
      exact hnot_act (by simp [hm])
    · have hed : s(v 1, v 3) ∈ (mk5 x y z hx hy hz).edges := by
        rcases (OrientedTriangle.mk_mem_edges_iff _ (1 : Fin 5) 3).mp he13 with hd | hd
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inl (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inr (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
      exact hnot_13 ((H 0).tri.tri_edges_subset _ ht hed)
    · have hed : s(v 1, v 4) ∈ (mk5 x y z hx hy hz).edges := by
        rcases (OrientedTriangle.mk_mem_edges_iff _ (1 : Fin 5) 4).mp he14 with hd | hd
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inl (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inr (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
      exact hnot_14 ((H 0).tri.tri_edges_subset _ ht hed)
    · have hed : s(v 2, v 4) ∈ (mk5 x y z hx hy hz).edges := by
        rcases (OrientedTriangle.mk_mem_edges_iff _ (2 : Fin 5) 4).mp he24 with hd | hd
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inl (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
        · exact ((mk5 x y z hx hy hz).mk_mem_edges_iff _ _).mpr (Or.inr (by
            simp only [mk5, OrientedTriangle.hasDirectedEdge_mk, hv.eq_iff] at hd ⊢; exact hd))
      exact hnot_24 ((H 0).tri.tri_edges_subset _ ht hed)
  refine ⟨check_tri a b c (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (by fin_cases s <;> decide) (by fin_cases s <;> simp [a, b, c]),
    check_tri a c d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (by fin_cases s <;> decide) (by fin_cases s <;> simp [a, c, d]),
    check_tri a b d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (by fin_cases s <;> decide) (by fin_cases s <;> simp [a, b, d]),
    check_tri b c d (by fin_cases s <;> decide) (by fin_cases s <;> decide)
      (by fin_cases s <;> decide) (by fin_cases s <;> simp [b, c, d])⟩

/-- In any `IsDisjointFlipSquare H₀ H₁ H₂ H₃`, the four triangles `(u₁,v₁,w₁),(u₁,w₁,z₁),(u₁,v₁,z₁),
(v₁,w₁,z₁)` of flip `1` are completely disjoint from the four triangles of flip `2`. -/
theorem disjointFlipSquare_all_eight_disjoint {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {H₀ H₁ H₂ H₃ : FlipTriangulation n outer}
    {u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : Fin (n + 3)}
    {huv1 : u₁ ≠ v₁} {hvw1 : v₁ ≠ w₁} {hwu1 : w₁ ≠ u₁} {hwz1 : w₁ ≠ z₁} {hzu1 : z₁ ≠ u₁}
    {hvz1 : v₁ ≠ z₁}
    {huv2 : u₂ ≠ v₂} {hvw2 : v₂ ≠ w₂} {hwu2 : w₂ ≠ u₂} {hwz2 : w₂ ≠ z₂} {hzu2 : z₂ ≠ u₂}
    {hvz2 : v₂ ≠ z₂}
    (hdisj : Disjoint
      ({OrientedTriangle.mk u₁ v₁ w₁ huv1 hvw1 hwu1,
        OrientedTriangle.mk u₁ w₁ z₁ hwu1.symm hwz1 hzu1} :
        Finset (OrientedTriangle (Fin (n + 3))))
      {OrientedTriangle.mk u₂ v₂ w₂ huv2 hvw2 hwu2,
        OrientedTriangle.mk u₂ w₂ z₂ hwu2.symm hwz2 hzu2})
    (hp1 : IsFlipPair H₀.tri H₁.tri u₁ v₁ w₁ z₁)
    (hp2 : IsFlipPair H₁.tri H₃.tri u₂ v₂ w₂ z₂)
    (hp3 : IsFlipPair H₀.tri H₂.tri u₂ v₂ w₂ z₂) :
    Disjoint
      ({OrientedTriangle.mk u₁ v₁ w₁ huv1 hvw1 hwu1,
        OrientedTriangle.mk u₁ w₁ z₁ hwu1.symm hwz1 hzu1,
        OrientedTriangle.mk u₁ v₁ z₁ huv1 hvz1 hzu1,
        OrientedTriangle.mk v₁ w₁ z₁ hvw1 hwz1 hvz1.symm} :
        Finset (OrientedTriangle (Fin (n + 3))))
      {OrientedTriangle.mk u₂ v₂ w₂ huv2 hvw2 hwu2,
        OrientedTriangle.mk u₂ w₂ z₂ hwu2.symm hwz2 hzu2,
        OrientedTriangle.mk u₂ v₂ z₂ huv2 hvz2 hzu2,
        OrientedTriangle.mk v₂ w₂ z₂ hvw2 hwz2 hvz2.symm} := by
  have hvz1_not : s(v₁, z₁) ∉ H₀.tri.edges := isFlipPair_notMem_edges_and_tris hp1
  have hvz2_not0 : s(v₂, z₂) ∉ H₀.tri.edges := isFlipPair_notMem_edges_and_tris hp3
  have hvz2_not1 : s(v₂, z₂) ∉ H₁.tri.edges := isFlipPair_notMem_edges_and_tris hp2
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp1 with ⟨_, _, _, _, _, _, -, ht1a, ht1b, ht1a', ht1b', -⟩
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp3 with ⟨_, _, _, _, _, _, -, ht2a, ht2b, -, -, -⟩
  rw [Finset.disjoint_iff_ne] at hdisj ⊢
  intro a ha b hb heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact hdisj _ (by simp) _ (by simp) heq
  · exact hdisj _ (by simp) _ (by simp) heq
  · exact hvz2_not0 (H₀.tri.tri_edges_subset _ (heq ▸ ht1a) (by simp))
  · exact hvz2_not0 (H₀.tri.tri_edges_subset _ (heq ▸ ht1a) (by simp))
  · exact hdisj _ (by simp) _ (by simp) heq
  · exact hdisj _ (by simp) _ (by simp) heq
  · exact hvz2_not0 (H₀.tri.tri_edges_subset _ (heq ▸ ht1b) (by simp))
  · exact hvz2_not0 (H₀.tri.tri_edges_subset _ (heq ▸ ht1b) (by simp))
  · exact hvz1_not (H₀.tri.tri_edges_subset _ (heq.symm ▸ ht2a) (by simp))
  · exact hvz1_not (H₀.tri.tri_edges_subset _ (heq.symm ▸ ht2b) (by simp))
  · exact hvz2_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht1a') (by simp))
  · exact hvz2_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht1a') (by simp))
  · exact hvz1_not (H₀.tri.tri_edges_subset _ (heq.symm ▸ ht2a) (by simp))
  · exact hvz1_not (H₀.tri.tri_edges_subset _ (heq.symm ▸ ht2b) (by simp))
  · exact hvz2_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht1b') (by simp))
  · exact hvz2_not1 (H₁.tri.tri_edges_subset _ (heq ▸ ht1b') (by simp))

/-! ### 2. Rational Flip Operators and Matrices (Equations 2.4--2.7, Remark 2.3) -/

/-- Ambient `K`-linear rational flip operator on `(u, v, w, z)` (`main-en.tex` L319--323,
eqs. `eq:operator-1`--`eq:operator-3`). -/
@[expose] def rationalQuadOp {m : ℕ} {K : Type*} [Field K] (ζ : Fin m → K) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    (OrientedTriangle (Fin m) → K) →ₗ[K] (OrientedTriangle (Fin m) → K) where
  toFun f t :=
    if t = OrientedTriangle.mk u v z huv hvz hzu then
      ((ζ u - ζ z) / (ζ u - ζ w)) * f (OrientedTriangle.mk u v w huv hvw hwu) +
        ((ζ u - ζ v) / (ζ u - ζ w)) * f (OrientedTriangle.mk u w z hwu.symm hwz hzu)
    else if t = OrientedTriangle.mk v w z hvw hwz hvz.symm then
      ((ζ z - ζ w) / (ζ u - ζ w)) * f (OrientedTriangle.mk u v w huv hvw hwu) +
        ((ζ v - ζ w) / (ζ u - ζ w)) * f (OrientedTriangle.mk u w z hwu.symm hwz hzu)
    else if t = OrientedTriangle.mk u v w huv hvw hwu ∨
        t = OrientedTriangle.mk u w z hwu.symm hwz hzu then
      0
    else f t
  map_add' f g := by ext t; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by
    ext t; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

theorem rationalQuadOp_apply {m : ℕ} {K : Type*} [Field K] (ζ : Fin m → K) (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z)
    (f : OrientedTriangle (Fin m) → K) (t : OrientedTriangle (Fin m)) :
    rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz f t =
      if t = OrientedTriangle.mk u v z huv hvz hzu then
        ((ζ u - ζ z) / (ζ u - ζ w)) * f (OrientedTriangle.mk u v w huv hvw hwu) +
          ((ζ u - ζ v) / (ζ u - ζ w)) * f (OrientedTriangle.mk u w z hwu.symm hwz hzu)
      else if t = OrientedTriangle.mk v w z hvw hwz hvz.symm then
        ((ζ z - ζ w) / (ζ u - ζ w)) * f (OrientedTriangle.mk u v w huv hvw hwu) +
          ((ζ v - ζ w) / (ζ u - ζ w)) * f (OrientedTriangle.mk u w z hwu.symm hwz hzu)
      else if t = OrientedTriangle.mk u v w huv hvw hwu ∨
          t = OrientedTriangle.mk u w z hwu.symm hwz hzu then
        0
      else f t := rfl

/-- Invariance of `rationalQuadOp` under `180°` cyclic rotation `(u, v, w, z) ↦ (w, z, u, v)`
(`main-en.tex` Remark 2.3, `rem:dots_algo`). -/
theorem rationalQuadOp_rot {m : ℕ} {K : Type*} [Field K] (ζ : Fin m → K) (hζ : Function.Injective ζ)
    (u v w z : Fin m)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    rationalQuadOp ζ w z u v hwz hzu hwu.symm huv hvw hvz.symm =
      rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz := by
  ext f t
  have h1 : OrientedTriangle.mk w z u hwz hzu hwu.symm =
      OrientedTriangle.mk u w z hwu.symm hwz hzu :=
    (OrientedTriangle.mk_cyclic u w z hwu.symm hwz hzu).symm
  have h2 : OrientedTriangle.mk w u v hwu huv hvw =
      OrientedTriangle.mk u v w huv hvw hwu :=
    OrientedTriangle.mk_cyclic w u v hwu huv hvw
  have h1' : OrientedTriangle.mk w z v hwz hvz.symm hvw =
      OrientedTriangle.mk v w z hvw hwz hvz.symm :=
    (OrientedTriangle.mk_cyclic v w z hvw hwz hvz.symm).symm
  have h2' : OrientedTriangle.mk z u v hzu huv hvz =
      OrientedTriangle.mk u v z huv hvz hzu :=
    OrientedTriangle.mk_cyclic z u v hzu huv hvz
  obtain ⟨_, _, _, _, _, hne12'⟩ := quad_four_tris_distinct u v w z huv hvw hwu hwz hzu hvz
  have hden : ζ u - ζ w ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu.symm)
  have hden' : ζ w - ζ u ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu)
  dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1', h2', h1, h2]
  by_cases ht1 : t = OrientedTriangle.mk u v z huv hvz hzu
  · subst ht1
    simp only [hne12', ↓reduceIte]
    field_simp; ring
  · by_cases ht2 : t = OrientedTriangle.mk v w z hvw hwz hvz.symm
    · subst ht2
      simp only [hne12'.symm, ↓reduceIte]
      field_simp; ring
    · simp only [ht1, ht2, ↓reduceIte]
      by_cases h_or : t = OrientedTriangle.mk u v w huv hvw hwu ∨
          t = OrientedTriangle.mk u w z hwu.symm hwz hzu
      · have h_or' : t = OrientedTriangle.mk u w z hwu.symm hwz hzu ∨
            t = OrientedTriangle.mk u v w huv hvw hwu := h_or.symm
        simp [h_or, h_or']
      · have h_or' : ¬(t = OrientedTriangle.mk u w z hwu.symm hwz hzu ∨
            t = OrientedTriangle.mk u v w huv hvw hwu) := fun h ↦ h_or h.symm
        simp [h_or, h_or']

/-- Canonical ambient `K`-linear operator associated to a single flip `IsSingleFlip H₁ H₂`. -/
noncomputable def rationalSingleFlipOp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    (OrientedTriangle (Fin (n + 3)) → K) →ₗ[K] (OrientedTriangle (Fin (n + 3)) → K) := by
  let u := h.choose
  let v := h.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose
  let z := h.choose_spec.choose_spec.choose_spec.choose
  let hp := (isFlipPair_iff _ _ _ _ _ _).mp h.choose_spec.choose_spec.choose_spec.choose_spec
  let huv := hp.choose
  let hvw := hp.choose_spec.choose
  let hwu := hp.choose_spec.choose_spec.choose
  let hwz := hp.choose_spec.choose_spec.choose_spec.choose
  let hzu := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hvz := hp.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  exact rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz

/-- `rationalSingleFlipOp` agrees with `rationalQuadOp` for any flip witness `(u, v, w, z)`. -/
theorem rationalSingleFlipOp_eq_quad {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    {u v w z : Fin (n + 3)} (hp : IsFlipPair H₁.tri H₂.tri u v w z)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) (hwz : w ≠ z) (hzu : z ≠ u) (hvz : v ≠ z) :
    rationalSingleFlipOp ζ h = rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz := by
  obtain ⟨u₀, v₀, w₀, z₀, hp₀, h0_uv, h0_vw, h0_wu, h0_wz, h0_zu, h0_vz, hdef⟩ :
      ∃ u₀ v₀ w₀ z₀ : Fin (n + 3), ∃ _ : IsFlipPair H₁.tri H₂.tri u₀ v₀ w₀ z₀,
        ∃ (h1 : u₀ ≠ v₀) (h2 : v₀ ≠ w₀) (h3 : w₀ ≠ u₀)
          (h4 : w₀ ≠ z₀) (h5 : z₀ ≠ u₀) (h6 : v₀ ≠ z₀),
          rationalSingleFlipOp ζ h = rationalQuadOp ζ u₀ v₀ w₀ z₀ h1 h2 h3 h4 h5 h6 :=
    ⟨_, _, _, _, h.choose_spec.choose_spec.choose_spec.choose_spec, _, _, _, _, _, _, rfl⟩
  rw [hdef]
  rcases quad_eq_or_rot_of_isFlipPair hp₀ hp with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rfl
  · exact rationalQuadOp_rot ζ hζ u v w z huv hvw hwu hwz hzu hvz

theorem rationalSingleFlipOp_supp {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂)
    (f : OrientedTriangle (Fin (n + 3)) → K) (hf : ∀ t ∉ H₁.tri.tris, f t = 0) :
    ∀ t ∉ H₂.tri.tris, rationalSingleFlipOp ζ h f t = 0 := by
  obtain ⟨u, v, w, z, hp⟩ := id h
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, ht1, ht2, ht1', ht2', hrest⟩
  rw [rationalSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz]
  intro t ht_not2
  dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hne1' : t ≠ OrientedTriangle.mk u v z huv hvz hzu := fun heq ↦ ht_not2 (heq ▸ ht1')
  have hne2' : t ≠ OrientedTriangle.mk v w z hvw hwz hvz.symm := fun heq ↦ ht_not2 (heq ▸ ht2')
  simp only [hne1', hne2', ↓reduceIte]
  split_ifs with hor
  · rfl
  · apply hf t; intro ht_in1
    rw [not_or] at hor
    have hm_er : t ∈ (H₁.tri.tris.erase _).erase _ :=
      Finset.mem_erase.mpr ⟨hor.2, Finset.mem_erase.mpr ⟨hor.1, ht_in1⟩⟩
    rw [hrest] at hm_er
    exact ht_not2 (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm_er))

/-- The $(2n + 1) \times (2n + 1)$ matrix $A^{H_1}_{H_2}$ of a single flip (`main-en.tex` L332,
Equation `equation:matrix_n_2`). -/
@[expose] noncomputable def rationalFlipMatrix {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K :=
  matOfAmbientOp H₁ H₂ (rationalSingleFlipOp ζ h)

theorem rationalFlipMatrix_def {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    rationalFlipMatrix ζ h = matOfAmbientOp H₁ H₂ (rationalSingleFlipOp ζ h) := rfl

/-! ### 3. Verification of Groupoid Relations II--IV and $\mathrm{GL}_{2n+1}$ Invertibility -/

theorem rationalFlipMatrix_mul_symm {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    rationalFlipMatrix ζ h.symm * rationalFlipMatrix ζ h = 1 := by
  rw [rationalFlipMatrix, rationalFlipMatrix,
    matOfAmbientOp_comp H₁ H₂ H₁ _ _ (rationalSingleFlipOp_supp ζ hζ h)]
  apply matOfAmbientOp_id_of_eq_on H₁
  intro f hf t ht_in1
  obtain ⟨u, v, w, z, hp⟩ := id h
  have hp_sym := hp.symm
  rcases (isFlipPair_iff _ _ _ _ _ _).mp hp with
    ⟨huv, hvw, hwu, hwz, hzu, hvz, -, ht1, ht2, -, -, -⟩
  have hvz_not : s(v, z) ∉ H₁.tri.edges := isFlipPair_notMem_edges_and_tris hp
  rw [LinearMap.comp_apply,
    rationalSingleFlipOp_eq_quad ζ hζ h hp huv hvw hwu hwz hzu hvz,
    rationalSingleFlipOp_eq_quad ζ hζ h.symm hp_sym hvw hwz hvz.symm hzu huv hwu]
  let t1 := OrientedTriangle.mk u v w huv hvw hwu
  let t2 := OrientedTriangle.mk u w z hwu.symm hwz hzu
  let t1' := OrientedTriangle.mk u v z huv hvz hzu
  let t2' := OrientedTriangle.mk v w z hvw hwz hvz.symm
  obtain ⟨hne12, hne1_1', hne1_2', hne2_1', hne2_2', hne12'⟩ :=
    quad_four_tris_distinct u v w z huv hvw hwu hwz hzu hvz
  have hc_vwu : OrientedTriangle.mk v w u hvw hwu huv = t1 :=
    (OrientedTriangle.mk_cyclic u v w huv hvw hwu).symm
  have hc_wzu : OrientedTriangle.mk w z u hwz hzu hwu.symm = t2 :=
    (OrientedTriangle.mk_cyclic u w z hwu.symm hwz hzu).symm
  have hc_vzu : OrientedTriangle.mk v z u hvz hzu huv = t1' :=
    (OrientedTriangle.mk_cyclic u v z huv hvz hzu).symm
  have hden1 : ζ u - ζ w ≠ 0 := sub_ne_zero.mpr (hζ.ne hwu.symm)
  have hden2 : ζ v - ζ z ≠ 0 := sub_ne_zero.mpr (hζ.ne hvz)
  set g := rationalQuadOp ζ u v w z huv hvw hwu hwz hzu hvz f with hg_def
  have hg1' : g t1' = ((ζ u - ζ z) / (ζ u - ζ w)) * f t1 +
      ((ζ u - ζ v) / (ζ u - ζ w)) * f t2 := by
    rw [hg_def]; dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk, t1, t2, t1']
    simp only [↓reduceIte]
  have hg2' : g t2' = ((ζ z - ζ w) / (ζ u - ζ w)) * f t1 +
      ((ζ v - ζ w) / (ζ u - ζ w)) * f t2 := by
    rw [hg_def]; dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk, t1, t2, t1', t2']
    simp only [hne12'.symm, ↓reduceIte]
  dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hc_vwu, hc_wzu, hc_vzu]
  change (if t = t1 then _ * g t2' + _ * g t1'
    else if t = t2 then _ * g t2' + _ * g t1'
    else if t = t2' ∨ t = t1' then 0 else g t) = f t
  by_cases h_eq1 : t = t1
  · subst h_eq1
    simp only [↓reduceIte, hg1', hg2']
    field_simp; ring
  · by_cases h_eq2 : t = t2
    · subst h_eq2
      simp only [h_eq1, ↓reduceIte, hg1', hg2']
      field_simp; ring
    · have hne_t1' : t ≠ t1' := fun heq ↦
        hvz_not (H₁.tri.tri_edges_subset _ (heq ▸ ht_in1) (by simp [t1']))
      have hne_t2' : t ≠ t2' := fun heq ↦
        hvz_not (H₁.tri.tri_edges_subset _ (heq ▸ ht_in1) (by simp [t2']))
      simp only [h_eq1, h_eq2, hne_t1', hne_t2', or_self, ↓reduceIte]
      rw [hg_def]; dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
      have h_eq1' : t ≠ OrientedTriangle.mk u v w huv hvw hwu := h_eq1
      have h_eq2' : t ≠ OrientedTriangle.mk u w z hwu.symm hwz hzu := h_eq2
      have hne_t1'' : t ≠ OrientedTriangle.mk u v z huv hvz hzu := hne_t1'
      have hne_t2'' : t ≠ OrientedTriangle.mk v w z hvw hwz hvz.symm := hne_t2'
      simp only [hne_t1'', hne_t2'', h_eq1', h_eq2', or_self, ↓reduceIte]

theorem rationalFlipMatrix_symm_mul {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    rationalFlipMatrix ζ h * rationalFlipMatrix ζ h.symm = 1 := by
  have hh : h.symm.symm = h := Subsingleton.elim _ _
  simpa [hh] using rationalFlipMatrix_mul_symm ζ hζ h.symm

/-- Invertible unit $A^{H_1}_{H_2} \in \mathrm{GL}_{2n+1}(K)$ of a single flip. -/
noncomputable def rationalFlipGL {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (h : IsSingleFlip H₁ H₂) :
    Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K where
  val := rationalFlipMatrix ζ h
  inv := rationalFlipMatrix ζ h.symm
  val_inv := rationalFlipMatrix_symm_mul ζ hζ h
  inv_val := rationalFlipMatrix_mul_symm ζ hζ h

private def rStep5 {K : Type*} [Field K] (z : Fin 5 → K) (s : Fin 5) :
    (OrientedTriangle (Fin 5) → K) →ₗ[K] (OrientedTriangle (Fin 5) → K) :=
  rationalQuadOp z (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)
    (by fin_cases s <;> decide) (by fin_cases s <;> decide) (by fin_cases s <;> decide)

/-- Local 5-step rational pentagon identity on `Fin 5`. -/
private theorem rational_pentagon_fin5 {K : Type*} [Field K] (z : Fin 5 → K)
    (hz : Function.Injective z) (f : OrientedTriangle (Fin 5) → K)
    (t : OrientedTriangle (Fin 5))
    (ht : t = OrientedTriangle.mk 0 1 2 (by decide) (by decide) (by decide) ∨
          t = OrientedTriangle.mk 0 2 3 (by decide) (by decide) (by decide) ∨
          t = OrientedTriangle.mk 0 3 4 (by decide) (by decide) (by decide)) :
    rStep5 z 4 (rStep5 z 3 (rStep5 z 2 (rStep5 z 1 (rStep5 z 0 f)))) t = f t := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h03 : z 0 - z 3 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h04 : z 0 - z 4 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h13 : z 1 - z 3 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h14 : z 1 - z 4 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h23 : z 2 - z 3 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h24 : z 2 - z 4 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h34 : z 3 - z 4 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h41 : z 4 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h30 : z 3 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  let t012 := OrientedTriangle.mk (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
  let t013 := OrientedTriangle.mk (0 : Fin 5) 1 3 (by decide) (by decide) (by decide)
  let t014 := OrientedTriangle.mk (0 : Fin 5) 1 4 (by decide) (by decide) (by decide)
  let t023 := OrientedTriangle.mk (0 : Fin 5) 2 3 (by decide) (by decide) (by decide)
  let t024 := OrientedTriangle.mk (0 : Fin 5) 2 4 (by decide) (by decide) (by decide)
  let t034 := OrientedTriangle.mk (0 : Fin 5) 3 4 (by decide) (by decide) (by decide)
  let t123 := OrientedTriangle.mk (1 : Fin 5) 2 3 (by decide) (by decide) (by decide)
  let t124 := OrientedTriangle.mk (1 : Fin 5) 2 4 (by decide) (by decide) (by decide)
  let t134 := OrientedTriangle.mk (1 : Fin 5) 3 4 (by decide) (by decide) (by decide)
  let t234 := OrientedTriangle.mk (2 : Fin 5) 3 4 (by decide) (by decide) (by decide)
  have e340 : OrientedTriangle.mk (3 : Fin 5) 4 0 (by decide) (by decide) (by decide) = t034 := by
    simp [t034]
  have e301 : OrientedTriangle.mk (3 : Fin 5) 0 1 (by decide) (by decide) (by decide) = t013 := by
    simp [t013]
  have e401 : OrientedTriangle.mk (4 : Fin 5) 0 1 (by decide) (by decide) (by decide) = t014 := by
    simp [t014]
  have e412 : OrientedTriangle.mk (4 : Fin 5) 1 2 (by decide) (by decide) (by decide) = t124 := by
    simp [t124]
  have e240 : OrientedTriangle.mk (2 : Fin 5) 4 0 (by decide) (by decide) (by decide) = t024 := by
    simp [t024]
  set g1 := rStep5 z 0 f with hg1
  set g2 := rStep5 z 1 g1 with hg2
  set g3 := rStep5 z 2 g2 with hg3
  set g4 := rStep5 z 3 g3 with hg4
  have s1_013 : g1 t013 = ((z 0 - z 3) / (z 0 - z 2)) * f t012 +
      ((z 0 - z 1) / (z 0 - z 2)) * f t023 := by
    rw [hg1]; simp [rStep5, rationalQuadOp, t012, t013, t023]
  have s1_123 : g1 t123 = ((z 3 - z 2) / (z 0 - z 2)) * f t012 +
      ((z 1 - z 2) / (z 0 - z 2)) * f t023 := by
    rw [hg1]; simp [rStep5, rationalQuadOp, t012, t023, t123]
  have s1_034 : g1 t034 = f t034 := by
    rw [hg1]; simp [rStep5, rationalQuadOp, t034]
  have s2_134 : g2 t134 = ((z 3 - z 1) / (z 3 - z 0)) * g1 t034 +
      ((z 3 - z 4) / (z 3 - z 0)) * g1 t013 := by
    rw [hg2]; simp [rStep5, rationalQuadOp, t134, e340, e301]
  have s2_014 : g2 t014 = ((z 1 - z 0) / (z 3 - z 0)) * g1 t034 +
      ((z 4 - z 0) / (z 3 - z 0)) * g1 t013 := by
    rw [hg2]; simp [rStep5, rationalQuadOp, t014, e340, e301]
  have s2_123 : g2 t123 = g1 t123 := by
    rw [hg2]; simp [rStep5, rationalQuadOp, t123]
  have s3_124 : g3 t124 = ((z 1 - z 4) / (z 1 - z 3)) * g2 t123 +
      ((z 1 - z 2) / (z 1 - z 3)) * g2 t134 := by
    rw [hg3]; simp [rStep5, rationalQuadOp, t124, t123, t134]
  have s3_234 : g3 t234 = ((z 4 - z 3) / (z 1 - z 3)) * g2 t123 +
      ((z 2 - z 3) / (z 1 - z 3)) * g2 t134 := by
    rw [hg3]; simp [rStep5, rationalQuadOp, t234, t123, t134]
  have s3_014 : g3 t014 = g2 t014 := by
    rw [hg3]; simp [rStep5, rationalQuadOp, t014]
  have s4_024 : g4 t024 = ((z 4 - z 2) / (z 4 - z 1)) * g3 t014 +
      ((z 4 - z 0) / (z 4 - z 1)) * g3 t124 := by
    rw [hg4]; simp [rStep5, rationalQuadOp, t024, e401, e412]
  have s4_012 : g4 t012 = ((z 2 - z 1) / (z 4 - z 1)) * g3 t014 +
      ((z 0 - z 1) / (z 4 - z 1)) * g3 t124 := by
    rw [hg4]; simp [rStep5, rationalQuadOp, t012, e401, e412]
  have s4_234 : g4 t234 = g3 t234 := by
    rw [hg4]; simp [rStep5, rationalQuadOp, t234]
  have s5_023 : rStep5 z 4 g4 t023 = ((z 2 - z 0) / (z 2 - z 4)) * g4 t234 +
      ((z 2 - z 3) / (z 2 - z 4)) * g4 t024 := by
    simp [rStep5, rationalQuadOp, t023, t234, e240]
  have s5_034 : rStep5 z 4 g4 t034 = ((z 0 - z 4) / (z 2 - z 4)) * g4 t234 +
      ((z 3 - z 4) / (z 2 - z 4)) * g4 t024 := by
    simp [rStep5, rationalQuadOp, t034, t234, e240]
  have s5_012 : rStep5 z 4 g4 t012 = g4 t012 := by
    simp [rStep5, rationalQuadOp, t012]
  rcases ht with rfl | rfl | rfl
  · change rStep5 z 4 g4 t012 = f t012
    rw [s5_012, s4_012, s3_014, s3_124, s2_014, s2_123, s2_134, s1_013, s1_123, s1_034]
    field_simp; ring
  · change rStep5 z 4 g4 t023 = f t023
    rw [s5_023, s4_234, s4_024, s3_234, s3_014, s3_124, s2_014, s2_123, s2_134,
      s1_013, s1_123, s1_034]
    field_simp; ring
  · change rStep5 z 4 g4 t034 = f t034
    rw [s5_034, s4_234, s4_024, s3_234, s3_014, s3_124, s2_014, s2_123, s2_134,
      s1_013, s1_123, s1_034]
    field_simp; ring

/-- Pushforward of `OrientedTriangle (Fin 5)` along an injective map `v : Fin 5 → Fin m`. -/
private noncomputable def pushTri5 {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v)
    (t : OrientedTriangle (Fin 5)) : OrientedTriangle (Fin m) :=
  let h0 := t.exists_mk
  let a := h0.choose; let b := h0.choose_spec.choose; let c := h0.choose_spec.choose_spec.choose
  let hab := h0.choose_spec.choose_spec.choose_spec.choose
  let hbc := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hca := h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  OrientedTriangle.mk (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hca)

private lemma pushTri5_mk {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v)
    (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    pushTri5 v hv (OrientedTriangle.mk a b c hab hbc hca) =
      OrientedTriangle.mk (v a) (v b) (v c) (hv.ne hab) (hv.ne hbc) (hv.ne hca) := by
  unfold pushTri5
  set h0 := (OrientedTriangle.mk a b c hab hbc hca).exists_mk
  have ht : OrientedTriangle.mk a b c hab hbc hca =
      OrientedTriangle.mk h0.choose h0.choose_spec.choose h0.choose_spec.choose_spec.choose _ _ _ :=
    h0.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact (pentagon_mk_eq_iff hv _ _ _ _ _ _).mpr ht.symm

private lemma pushTri5_injective {m : ℕ} (v : Fin 5 → Fin m) (hv : Function.Injective v) :
    Function.Injective (pushTri5 v hv) := by
  intro t₁ t₂ heq
  rcases t₁.exists_mk with ⟨a₁, b₁, c₁, h1, h2, h3, rfl⟩
  rcases t₂.exists_mk with ⟨a₂, b₂, c₂, h4, h5, h6, rfl⟩
  rw [pushTri5_mk, pushTri5_mk] at heq
  exact (pentagon_mk_eq_iff hv h1 h2 h3 h4 h5 h6).mp heq

private lemma pullback_rationalQuadOp {m : ℕ} {K : Type*} [Field K]
    (ζ : Fin m → K) (v : Fin 5 → Fin m) (hv : Function.Injective v)
    (a b c d : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hcd : c ≠ d) (hda : d ≠ a) (hbd : b ≠ d)
    (f : OrientedTriangle (Fin m) → K) (t : OrientedTriangle (Fin 5)) :
    rationalQuadOp ζ (v a) (v b) (v c) (v d)
      (hv.ne hab) (hv.ne hbc) (hv.ne hca) (hv.ne hcd) (hv.ne hda) (hv.ne hbd) f
      (pushTri5 v hv t) =
    rationalQuadOp (ζ ∘ v) a b c d hab hbc hca hcd hda hbd
      (fun x ↦ f (pushTri5 v hv x)) t := by
  rcases t.exists_mk with ⟨x, y, z, hx, hy, hz, rfl⟩
  dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  simp only [pushTri5_mk, orientedTriangle_mk_eq_mk_iff, hv.eq_iff]

/-- General commutation lemma for two operators supported on disjoint finite sets `S₁, S₂`. -/
theorem comm_of_disjoint_support {α R : Type*} {S₁ S₂ : Finset α}
    (hdisj : Disjoint S₁ S₂) (Q₁ Q₂ : (α → R) → (α → R))
    (h1_out : ∀ g t, t ∉ S₁ → Q₁ g t = g t)
    (h1_loc : ∀ g₁ g₂, (∀ x ∈ S₁, g₁ x = g₂ x) → ∀ t ∈ S₁, Q₁ g₁ t = Q₁ g₂ t)
    (h2_out : ∀ g t, t ∉ S₂ → Q₂ g t = g t)
    (h2_loc : ∀ g₁ g₂, (∀ x ∈ S₂, g₁ x = g₂ x) → ∀ t ∈ S₂, Q₂ g₁ t = Q₂ g₂ t)
    (f : α → R) (t : α) :
    Q₂ (Q₁ f) t = Q₁ (Q₂ f) t := by
  by_cases ht1 : t ∈ S₁
  · have ht2 : t ∉ S₂ := Finset.disjoint_left.mp hdisj ht1
    rw [h2_out _ _ ht2, eq_comm]
    exact h1_loc (Q₂ f) f (fun x hx ↦ h2_out f x (Finset.disjoint_left.mp hdisj hx)) t ht1
  · by_cases ht2 : t ∈ S₂
    · rw [h1_out _ _ ht1]
      exact h2_loc (Q₁ f) f (fun x hx ↦ h1_out f x (Finset.disjoint_right.mp hdisj hx)) t ht2
    · rw [h2_out _ _ ht2, h1_out _ _ ht1, h1_out _ _ ht1, h2_out _ _ ht2]

/-- Relation III (`rel:5_cycle`) for `rationalFlipMatrix`: the 5-step product around any
`IsPentagonCycle` equals the identity matrix. -/
theorem rationalFlipMatrix_pentagon {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    (H : Fin 5 → FlipTriangulation n outer) (v : Fin 5 → Fin (n + 3))
    (hp : IsPentagonCycle H v) :
    rationalFlipMatrix ζ ⟨_, _, _, _, hp.2 4⟩ *
      rationalFlipMatrix ζ ⟨_, _, _, _, hp.2 3⟩ *
      rationalFlipMatrix ζ ⟨_, _, _, _, hp.2 2⟩ *
      rationalFlipMatrix ζ ⟨_, _, _, _, hp.2 1⟩ *
      rationalFlipMatrix ζ ⟨_, _, _, _, hp.2 0⟩ = 1 := by
  let h0 : IsSingleFlip (H 0) (H 1) := ⟨_, _, _, _, hp.2 0⟩
  let h1 : IsSingleFlip (H 1) (H 2) := ⟨_, _, _, _, hp.2 1⟩
  let h2 : IsSingleFlip (H 2) (H 3) := ⟨_, _, _, _, hp.2 2⟩
  let h3 : IsSingleFlip (H 3) (H 4) := ⟨_, _, _, _, hp.2 3⟩
  let h4 : IsSingleFlip (H 4) (H 0) := ⟨_, _, _, _, hp.2 4⟩
  change matOfAmbientOp (H 4) (H 0) (rationalSingleFlipOp ζ h4) *
      matOfAmbientOp (H 3) (H 4) (rationalSingleFlipOp ζ h3) *
      matOfAmbientOp (H 2) (H 3) (rationalSingleFlipOp ζ h2) *
      matOfAmbientOp (H 1) (H 2) (rationalSingleFlipOp ζ h1) *
      matOfAmbientOp (H 0) (H 1) (rationalSingleFlipOp ζ h0) = 1
  rw [matOfAmbientOp_comp (H 3) (H 4) (H 0) _ _ (rationalSingleFlipOp_supp ζ hζ h3),
    matOfAmbientOp_comp (H 2) (H 3) (H 0) _ _ (rationalSingleFlipOp_supp ζ hζ h2),
    matOfAmbientOp_comp (H 1) (H 2) (H 0) _ _ (rationalSingleFlipOp_supp ζ hζ h1),
    matOfAmbientOp_comp (H 0) (H 1) (H 0) _ _ (rationalSingleFlipOp_supp ζ hζ h0)]
  apply matOfAmbientOp_id_of_eq_on (H 0)
  intro f _ t ht_in
  have hv := hp.1
  let qOp (s : Fin 5) := rationalQuadOp ζ (v (3 * s)) (v (3 * s + 1)) (v (3 * s + 2))
    (v (3 * s + 3))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
    (hv.ne (by fin_cases s <;> decide)) (hv.ne (by fin_cases s <;> decide))
  have hq0 : rationalSingleFlipOp ζ h0 = qOp 0 :=
    rationalSingleFlipOp_eq_quad ζ hζ h0 (hp.2 0) _ _ _ _ _ _
  have hq1 : rationalSingleFlipOp ζ h1 = qOp 1 :=
    rationalSingleFlipOp_eq_quad ζ hζ h1 (hp.2 1) _ _ _ _ _ _
  have hq2 : rationalSingleFlipOp ζ h2 = qOp 2 :=
    rationalSingleFlipOp_eq_quad ζ hζ h2 (hp.2 2) _ _ _ _ _ _
  have hq3 : rationalSingleFlipOp ζ h3 = qOp 3 :=
    rationalSingleFlipOp_eq_quad ζ hζ h3 (hp.2 3) _ _ _ _ _ _
  have hq4 : rationalSingleFlipOp ζ h4 = qOp 4 :=
    rationalSingleFlipOp_eq_quad ζ hζ h4 (hp.2 4) _ _ _ _ _ _
  change (rationalSingleFlipOp ζ h4
    (rationalSingleFlipOp ζ h3
      (rationalSingleFlipOp ζ h2
        (rationalSingleFlipOp ζ h1
          (rationalSingleFlipOp ζ h0 f))))) t = f t
  rw [hq0, hq1, hq2, hq3, hq4]
  obtain ⟨_, _, _, hdisj⟩ := pentagonCycle_active_and_disjoint hp
  let p012 := OrientedTriangle.mk (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
  let p023 := OrientedTriangle.mk (0 : Fin 5) 2 3 (by decide) (by decide) (by decide)
  let p034 := OrientedTriangle.mk (0 : Fin 5) 3 4 (by decide) (by decide) (by decide)
  by_cases ht_act : t = pushTri5 v hv p012 ∨ t = pushTri5 v hv p023 ∨ t = pushTri5 v hv p034
  · have step5 : ∀ (s : Fin 5) (g : OrientedTriangle (Fin (n + 3)) → K),
        (fun x ↦ qOp s g (pushTri5 v hv x)) =
          rStep5 (ζ ∘ v) s (fun x ↦ g (pushTri5 v hv x)) := fun s g ↦
      funext fun x ↦ pullback_rationalQuadOp ζ v hv (3 * s) (3 * s + 1) (3 * s + 2) (3 * s + 3)
        _ _ _ _ _ _ g x
    have eval_p : ∀ p : OrientedTriangle (Fin 5),
        (p = p012 ∨ p = p023 ∨ p = p034) →
        qOp 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f)))) (pushTri5 v hv p) = f (pushTri5 v hv p) := by
      intro p hp_mem
      have hp5 : qOp 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f)))) (pushTri5 v hv p) =
          rStep5 (ζ ∘ v) 4 (fun x ↦ qOp 3 (qOp 2 (qOp 1 (qOp 0 f))) (pushTri5 v hv x)) p :=
        congrFun (step5 4 (qOp 3 (qOp 2 (qOp 1 (qOp 0 f))))) p
      rw [hp5, step5 3, step5 2, step5 1, step5 0]
      exact rational_pentagon_fin5 (ζ ∘ v) (hζ.comp hv) (fun x ↦ f (pushTri5 v hv x)) p hp_mem
    rcases ht_act with rfl | rfl | rfl
    · exact eval_p p012 (Or.inl rfl)
    · exact eval_p p023 (Or.inr (Or.inl rfl))
    · exact eval_p p034 (Or.inr (Or.inr rfl))
  · let m012 := OrientedTriangle.mk (v 0) (v 1) (v 2)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    let m023 := OrientedTriangle.mk (v 0) (v 2) (v 3)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    let m034 := OrientedTriangle.mk (v 0) (v 3) (v 4)
      (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    have ht_not : t ∉ ({m012, m023, m034} : Finset (OrientedTriangle (Fin (n + 3)))) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      apply ht_act
      simpa only [p012, p023, p034, pushTri5_mk] using hm
    have hfix : ∀ (s : Fin 5) (g : OrientedTriangle (Fin (n + 3)) → K), qOp s g t = g t := by
      intro s g
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hdisj s t ht_in ht_not
      dsimp only [qOp, rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hn1, hn2, hn3, hn4]
    rw [hfix 4, hfix 3, hfix 2, hfix 1, hfix 0]

/-- Relation IV (`rel:far_commute`) for `rationalFlipMatrix`: flips in disjoint pairs of triangles
commute. -/
theorem rationalFlipMatrix_far_commute {n : ℕ} {outer : Fin 3 → Fin (n + 3)} {K : Type*} [Field K]
    (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₀ H₁ H₂ H₃ : FlipTriangulation n outer}
    (h1 : IsSingleFlip H₀ H₁) (h2 : IsSingleFlip H₁ H₃)
    (h3 : IsSingleFlip H₀ H₂) (h4 : IsSingleFlip H₂ H₃)
    (hsq : IsDisjointFlipSquare H₀ H₁ H₂ H₃) :
    rationalFlipMatrix ζ h2 * rationalFlipMatrix ζ h1 =
      rationalFlipMatrix ζ h4 * rationalFlipMatrix ζ h3 := by
  rw [rationalFlipMatrix, rationalFlipMatrix, rationalFlipMatrix, rationalFlipMatrix,
    matOfAmbientOp_comp H₀ H₁ H₃ _ _ (rationalSingleFlipOp_supp ζ hζ h1),
    matOfAmbientOp_comp H₀ H₂ H₃ _ _ (rationalSingleFlipOp_supp ζ hζ h3)]
  rcases hsq with ⟨u₁, v₁, w₁, z₁, u₂, v₂, w₂, z₂,
    huv1, hvw1, hwu1, hwz1, hzu1, huv2, hvw2, hwu2, hwz2, hzu2,
    hdisj, hp1, hp2, hp3, hp4⟩
  have hvz1 : v₁ ≠ z₁ := by
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp1 with ⟨_, _, _, _, _, hvz, -⟩; exact hvz
  have hvz2 : v₂ ≠ z₂ := by
    rcases (isFlipPair_iff _ _ _ _ _ _).mp hp3 with ⟨_, _, _, _, _, hvz, -⟩; exact hvz
  have hd8 := disjointFlipSquare_all_eight_disjoint
    (hvz1 := hvz1) (hvz2 := hvz2) hdisj hp1 hp2 hp3
  rw [rationalSingleFlipOp_eq_quad ζ hζ h1 hp1 huv1 hvw1 hwu1 hwz1 hzu1 hvz1,
    rationalSingleFlipOp_eq_quad ζ hζ h4 hp4 huv1 hvw1 hwu1 hwz1 hzu1 hvz1,
    rationalSingleFlipOp_eq_quad ζ hζ h2 hp2 huv2 hvw2 hwu2 hwz2 hzu2 hvz2,
    rationalSingleFlipOp_eq_quad ζ hζ h3 hp3 huv2 hvw2 hwu2 hwz2 hzu2 hvz2]
  congr 1
  ext f t
  change rationalQuadOp ζ u₂ v₂ w₂ z₂ _ _ _ _ _ _ (rationalQuadOp ζ u₁ v₁ w₁ z₁ _ _ _ _ _ _ f) t =
    rationalQuadOp ζ u₁ v₁ w₁ z₁ _ _ _ _ _ _ (rationalQuadOp ζ u₂ v₂ w₂ z₂ _ _ _ _ _ _ f) t
  have hloc : ∀ (a b c d : Fin (n + 3)) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
      (hcd : c ≠ d) (hda : d ≠ a) (hbd : b ≠ d),
      (∀ g x, x ∉ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _) →
        rationalQuadOp ζ a b c d hab hbc hca hcd hda hbd g x = g x) ∧
      (∀ g₁ g₂, (∀ y ∈ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _), g₁ y = g₂ y) →
        ∀ x ∈ ({OrientedTriangle.mk a b c hab hbc hca,
          OrientedTriangle.mk a c d hca.symm hcd hda,
          OrientedTriangle.mk a b d hab hbd hda,
          OrientedTriangle.mk b c d hbc hcd hbd.symm} : Finset _),
          rationalQuadOp ζ a b c d hab hbc hca hcd hda hbd g₁ x =
            rationalQuadOp ζ a b c d hab hbc hca hcd hda hbd g₂ x) := by
    intro a b c d hab hbc hca hcd hda hbd
    refine ⟨fun g x hx ↦ ?_, fun g₁ g₂ hg x hx ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    · have e1 : g₁ (OrientedTriangle.mk a b c hab hbc hca) =
          g₂ (OrientedTriangle.mk a b c hab hbc hca) := hg _ (by simp)
      have e2 : g₁ (OrientedTriangle.mk a c d hca.symm hcd hda) =
          g₂ (OrientedTriangle.mk a c d hca.symm hcd hda) := hg _ (by simp)
      dsimp only [rationalQuadOp, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h_if1 h_if2 h_if3
      · rw [e1, e2]
      · rw [e1, e2]
      · rfl
      · exact hg x hx
  obtain ⟨h1_out, h1_loc⟩ := hloc u₁ v₁ w₁ z₁ huv1 hvw1 hwu1 hwz1 hzu1 hvz1
  obtain ⟨h2_out, h2_loc⟩ := hloc u₂ v₂ w₂ z₂ huv2 hvw2 hwu2 hwz2 hzu2 hvz2
  exact comm_of_disjoint_support hd8 _ _ h1_out h1_loc h2_out h2_loc f t

/-! ### 4. Theorem 2.2: The Rational Matrix Representation Functor $f_{n+3}$ -/

/-- **Theorem 2.2** over an arbitrary field $K$ (`main-en.tex` L350--373): for any injective
assignment $\zeta : \mathrm{Fin}(n + 3) \to K$, `rationalFieldRepFunctor` is a groupoid functor
$\overset{abc}{\mathcal{G}}^4_{n+3} \to \mathrm{GL}_{2n+1}(K)$. -/
noncomputable def rationalFieldRepFunctor {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ) :
    AbstractFlipGroupoid n outer ⥤
      SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K) :=
  AbstractFlipGroupoid.liftFunctor
    (fun _ ↦ SingleObj.star (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) K))
    (fun h ↦ rationalFlipGL ζ hζ h)
    (fun h ↦ Units.ext (rationalFlipMatrix_mul_symm ζ hζ h))
    (fun H v hp ↦ Units.ext (by
      simp only [SingleObj.comp_as_mul, SingleObj.id_as_one, Units.val_one]
      exact rationalFlipMatrix_pentagon ζ hζ H v hp))
    (fun h1 h2 h3 h4 hsq ↦ Units.ext (rationalFlipMatrix_far_commute ζ hζ h1 h2 h3 h4 hsq))

/-- **Theorem 2.2** over $\mathbb{Q}$ (`main-en.tex` L350, L365--367): the rational matrix
representation $f_{n+3} : \overset{abc}{\mathcal{G}}^4_{n+3} \to \mathrm{GL}_{2n+1}(\mathbb{Q})$. -/
noncomputable abbrev rationalRepFunctor {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    (ζ : Fin (n + 3) → ℚ) (hζ : Function.Injective ζ) :
    AbstractFlipGroupoid n outer ⥤
      SingleObj (Matrix.GeneralLinearGroup (Fin (2 * n + 1)) ℚ) :=
  rationalFieldRepFunctor ζ hζ

/-- Standard pairwise-distinct rational parameters $\zeta_i = i + 1 \in \mathbb{Q}$ matching
$1$-indexed labels $1, \dots, n + 3$. -/
@[expose] def stdRatParams (n : ℕ) : Fin (n + 3) → ℚ := fun i ↦ (i.1 + 1 : ℚ)

theorem stdRatParams_def (n : ℕ) : stdRatParams n = fun i ↦ (i.1 + 1 : ℚ) := rfl

theorem stdRatParams_injective (n : ℕ) : Function.Injective (stdRatParams n) := fun i j h ↦ by
  simp only [stdRatParams, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

/-- Reversed matrix product $A_m \cdots A_1$ along a `FlipWord` (`main-en.tex` L362,
Equation `eq:h`). -/
@[expose] noncomputable def rationalWordMatrixProduct {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) :
    ∀ {H₁ H₂ : FlipTriangulation n outer},
      FlipWord H₁ H₂ → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K
  | _, _, .nil _ => 1
  | _, _, .cons h w => rationalWordMatrixProduct ζ w * rationalFlipMatrix ζ h

/-- Formula (`eq:h`, `main-en.tex` L362): evaluating `rationalFieldRepFunctor` on a word
$g_1 \cdots g_m$ yields the reversed matrix product $A_m \cdots A_1$. -/
theorem rationalFieldRepFunctor_ofWord_val {n : ℕ} {outer : Fin 3 → Fin (n + 3)}
    {K : Type*} [Field K] (ζ : Fin (n + 3) → K) (hζ : Function.Injective ζ)
    {H₁ H₂ : FlipTriangulation n outer} (w : FlipWord H₁ H₂) :
    ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.ofWord w)).val =
      rationalWordMatrixProduct ζ w := by
  induction w with
  | nil _ => rfl
  | cons h w ih =>
    rw [AbstractFlipGroupoid.ofWord_cons, Functor.map_comp]
    change (rationalFieldRepFunctor ζ hζ |>.map (AbstractFlipGroupoid.ofWord w)).val *
        ((rationalFieldRepFunctor ζ hζ).map (AbstractFlipGroupoid.flipGen h)).val =
      rationalWordMatrixProduct ζ w * rationalFlipMatrix ζ h
    rw [ih]
    congr 1
    unfold rationalFieldRepFunctor
    rw [AbstractFlipGroupoid.liftFunctor_map_flipGen]
    rfl

end Papers.arxiv_2606_20473

end
