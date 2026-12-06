module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28014.YoungSymmetry

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Cylinders, Shift Maps, Bi-Infinite Domains, and Young Cylinder Duality

Formalization of Sections 5.3, 6.4, 7.1, and 8.2 of Joe Fox and Thomas Garrity, *The Natural
Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal Symmetry
from Young Conjugation* (`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, lines 518–539,
675–708, 864–923, and 1584–1591): homogeneous and affine cylinders (`extTriCylinder`,
`affineTriCylinder`), bi-infinite orbit domains and equivalences (`extTriBiDomain`,
`extTriBiDomainEquiv`, `affineTriBiDomain`, `affineTriBiDomainEquiv`), exact 1-step and $k$-step
shift formulas, preimage relations, projection correspondence, non-vacuity, four-region
identifications, and full Young cylinder duality under $\mathcal{Y}$ and $\mathcal{Y}_A$.

## Formalization notes

- `Garrity-Fox_Tree_Structure.tex`, lines 531 and 699: the printed cylinder shift formulas exhibit
  an off-by-one shift $(i_{k+1}, \dots, i_{n_1}) \times [i_k, \dots, i_0, \dots]$ (with stray
  subscript $i_{k_0}$ for $i_0$) instead of $(i_k, \dots, i_{n_1}) \times
  [i_{k-1}, \dots, i_0, \dots]$. The repaired shift laws are proved in
  `image_iterate_extTriMap_extTriCylinder` and `image_iterate_affineTriMap_affineTriCylinder`,
  with counterexamples at $k = 1$ in `extTriCylinder_shift_sourceFormula_counterexample` and
  `affineTriCylinder_shift_sourceFormula_counterexample`.
- `Garrity-Fox_Tree_Structure.tex`, lines 864 and 1129: line 1129 lists
  $\tilde{\triangle}_{(0) \times [0]}^A$ twice instead of $\tilde{\triangle}_{(1) \times [1]}^A$
  (while line 864 and the accompanying diagrams at lines 908–911 and 1172–1175 label all four
  1-step cylinders accurately).
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

section Helpers

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 :=
  (em (b = 0)).imp_right fun h ↦ Fin.ext (by have := b.isLt; omega)

private lemma bijOn_of_inv {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun x hx y hy h ↦ by rw [← hgf x hx, ← hgf y hy, h], fun y hy ↦ ⟨g y, hg y hy, hfg y hy⟩⟩

private lemma bijOn_invol_iff {α : Type*} {f : α → α} {P A B : Set α}
    (hA : A ⊆ P) (hB : B ⊆ P) (hinv : ∀ x ∈ P, f (f x) = x)
    (hAB : ∀ x ∈ P, f x ∈ B ↔ x ∈ A) (hBA : ∀ x ∈ P, f x ∈ A ↔ x ∈ B) : Set.BijOn f A B :=
  bijOn_of_inv (fun _ h ↦ (hAB _ (hA h)).mpr h) (fun _ h ↦ (hBA _ (hB h)).mpr h)
    (fun _ h ↦ hinv _ (hA h)) (fun _ h ↦ hinv _ (hB h))

private lemma image_inv_of_image {α : Type*} {f g : α → α} {A B : Set α}
    (h : f '' A = B) (hgf : ∀ x ∈ A, g (f x) = x) : g '' B = A := by
  rw [← h, ← Set.image_comp]; exact (Set.image_congr hgf).trans (by simp)

private lemma iterate_intertwine {α β : Type*} {π : α → β} {f : α → α} {g : β → β} {U : Set α}
    (h : ∀ y ∈ U, π (f y) = g (π y)) {x : α} {r : ℕ} (hx : ∀ j < r, f^[j] x ∈ U) :
    π (f^[r] x) = g^[r] (π x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      h _ (hx r (Nat.lt_succ_self r)), ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)]

private lemma cyl_mem_shift {α : Type*} {f g : α → α} {P : Set α} {F B : Fin 2 → Set α}
    {a : Fin 2} {fwd bwd : List (Fin 2)} {x : α} (hmaps : ∀ b, ∀ y ∈ F b, f y ∈ B b)
    (hBsub : ∀ b, B b ⊆ P) (hinv : ∀ b, ∀ y ∈ F b, g (f y) = y)
    (hx : x ∈ P ∧ (∀ r (hr : r < (a :: fwd).length), f^[r] x ∈ F (a :: fwd)[r]) ∧
      (∀ l (hl : l < bwd.length), g^[l] x ∈ B bwd[l])) :
    f x ∈ P ∧ (∀ r (hr : r < fwd.length), f^[r] (f x) ∈ F fwd[r]) ∧
      (∀ l (hl : l < (a :: bwd).length), g^[l] (f x) ∈ B (a :: bwd)[l]) := by
  have hx0 : x ∈ F a := by simpa using hx.2.1 0 (Nat.zero_lt_succ _)
  refine ⟨hBsub a (hmaps a x hx0),
    fun r hr ↦ by rw [← Function.iterate_succ_apply]; exact hx.2.1 (r + 1) (Nat.succ_lt_succ hr),
    fun l hl ↦ ?_⟩
  cases l with
  | zero => simpa using hmaps a x hx0
  | succ l =>
      rw [Function.iterate_succ_apply, hinv a x hx0]; exact hx.2.2 l (Nat.lt_of_succ_lt_succ hl)

private lemma cyl_image_shift {α : Type*} {f g : α → α} {P : Set α} {F B : Fin 2 → Set α}
    (hmaps : ∀ b, ∀ y ∈ F b, f y ∈ B b) (hmaps' : ∀ b, ∀ y ∈ B b, g y ∈ F b)
    (hFsub : ∀ b, F b ⊆ P) (hBsub : ∀ b, B b ⊆ P)
    (hgf : ∀ b, ∀ x ∈ F b, g (f x) = x) (hfg : ∀ b, ∀ y ∈ B b, f (g y) = y)
    (a : Fin 2) (fwd bwd : List (Fin 2)) :
    f '' {x ∈ P | (∀ r (hr : r < (a :: fwd).length), f^[r] x ∈ F (a :: fwd)[r]) ∧
        (∀ l (hl : l < bwd.length), g^[l] x ∈ B bwd[l])} =
      {y ∈ P | (∀ r (hr : r < fwd.length), f^[r] y ∈ F fwd[r]) ∧
        (∀ l (hl : l < (a :: bwd).length), g^[l] y ∈ B (a :: bwd)[l])} := by
  ext y; refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ cyl_mem_shift hmaps hBsub hgf hx, fun hy ↦ ?_⟩
  have h := cyl_mem_shift hmaps' hFsub hfg ⟨hy.1, hy.2.2, hy.2.1⟩
  exact ⟨g y, ⟨h.1, h.2.2, h.2.1⟩, hfg a y (by simpa using hy.2.2 0 (Nat.zero_lt_succ _))⟩

private lemma cyl_image_iterate {α : Type*} {f : α → α} {C : List (Fin 2) → List (Fin 2) → Set α}
    (hstep : ∀ a fwd bwd, f '' C (a :: fwd) bwd = C fwd (a :: bwd))
    (fwd bwd : List (Fin 2)) {k : ℕ} (hk : k ≤ fwd.length) :
    f^[k] '' C fwd bwd = C (fwd.drop k) ((fwd.take k).reverse ++ bwd) := by
  induction k generalizing fwd bwd with
  | zero => simp
  | succ k ih => cases fwd with
    | nil => exact absurd hk (by simp)
    | cons a rest =>
        rw [Function.iterate_succ, Set.image_comp, hstep, ih _ _ (Nat.le_of_succ_le_succ hk)]; simp

private lemma biDom_mem_shift {α : Type*} {f g : α → α} {P U V : Set α}
    (hmaps : ∀ x ∈ U, f x ∈ V) (hVsub : V ⊆ P) (hgf : ∀ x ∈ U, g (f x) = x)
    {x : α} (hx : x ∈ P ∧ (∀ n, f^[n] x ∈ U) ∧ (∀ n, g^[n] x ∈ V)) :
    f x ∈ P ∧ (∀ n, f^[n] (f x) ∈ U) ∧ (∀ n, g^[n] (f x) ∈ V) := by
  refine ⟨hVsub (hmaps x (hx.2.1 0)), fun n ↦ by rw [← Function.iterate_succ_apply]; exact hx.2.1 _,
    fun n ↦ ?_⟩
  cases n with
  | zero => simpa using hmaps x (hx.2.1 0)
  | succ n => rw [Function.iterate_succ_apply, hgf x (hx.2.1 0)]; exact hx.2.2 n

private lemma cyl_preimage_cons {α : Type*} {f g : α → α} {D U A B : Set α}
    (hmaps : f '' A = B) (hinv : g '' B = A) (hDsub : D ⊆ U) (hgf : ∀ x ∈ U, g (f x) = x) :
    D ∩ f ⁻¹' B = D ∩ A := by
  ext x; refine ⟨fun ⟨hd, hx⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hx⟩ ↦ ⟨hd, hmaps ▸ ⟨x, hx, rfl⟩⟩⟩
  have : g (f x) ∈ A := hinv ▸ ⟨f x, hx, rfl⟩; rwa [hgf x (hDsub hd)] at this

private lemma proj_iterate_pullback {α β : Type*} {π : α → β} {f : α → α} {g : β → β}
    {P : Set α} {L : ℕ} {U : ∀ k < L, Set α} {V : ∀ k < L, Set β} {x : α}
    (hinter : ∀ y ∈ P, π (f y) = g (π y))
    (hiff : ∀ k (hk : k < L), ∀ y ∈ P, π y ∈ V k hk ↔ y ∈ U k hk)
    (hstep : ∀ k (hk : k < L), ∀ y ∈ U k hk, f y ∈ P) (hx : x ∈ P) :
    (∀ k (hk : k < L), g^[k] (π x) ∈ V k hk) ↔ (∀ k (hk : k < L), f^[k] x ∈ U k hk) := by
  refine ⟨fun hV ↦ ?_, fun hU k hk ↦ ?_⟩
  · suffices key : ∀ r (hr : r < L), f^[r] x ∈ U r hr ∧ ∀ j ≤ r, f^[j] x ∈ P from
      fun r hr ↦ (key r hr).1
    intro r; induction r with
    | zero => intro hr; exact ⟨(hiff 0 hr x hx).mp (by simpa using hV 0 hr),
        fun j hj ↦ by rw [Nat.le_zero.mp hj]; simpa using hx⟩
    | succ r ih =>
        intro hr; obtain ⟨hrU, hprev⟩ := ih (Nat.lt_of_succ_lt hr)
        have hP' : f^[r + 1] x ∈ P := by
          rw [Function.iterate_succ_apply']; exact hstep r (Nat.lt_of_succ_lt hr) _ hrU
        have hpi := iterate_intertwine hinter fun j hj ↦ hprev j (Nat.lt_succ_iff.mp hj)
        exact ⟨(hiff (r + 1) hr _ hP').mp (hpi ▸ hV (r + 1) hr), fun j hj ↦
          (Nat.eq_or_lt_of_le hj).elim (· ▸ hP') fun h ↦ hprev j (Nat.lt_succ_iff.mp h)⟩
  · have hP : ∀ j ≤ k, f^[j] x ∈ P := fun j hj ↦ by cases j with
      | zero => simpa using hx
      | succ j => rw [Function.iterate_succ_apply']
                  exact hstep j (lt_of_lt_of_le (Nat.lt_succ_self j) (hj.trans hk.le)) _ (hU j _)
    rw [← iterate_intertwine hinter fun j hj ↦ hP j hj.le]
    exact (hiff k hk _ (hP k le_rfl)).mpr (hU k hk)

private lemma proj_iterate_pullback_all {α β : Type*} {π : α → β} {f : α → α} {g : β → β}
    {P U : Set α} {V : Set β} {x : α} (hinter : ∀ y ∈ P, π (f y) = g (π y))
    (hiff : ∀ y ∈ P, π y ∈ V ↔ y ∈ U) (hstep : ∀ y ∈ U, f y ∈ P) (hx : x ∈ P) :
    (∀ n, g^[n] (π x) ∈ V) ↔ (∀ n, f^[n] x ∈ U) := by
  have hL : ∀ L, (∀ k < L, g^[k] (π x) ∈ V) ↔ (∀ k < L, f^[k] x ∈ U) := fun L ↦
    proj_iterate_pullback (U := fun _ _ ↦ U) (V := fun _ _ ↦ V) hinter (fun _ _ ↦ hiff)
      (fun _ _ ↦ hstep) hx
  exact ⟨fun h n ↦ (hL (n + 1)).mp (fun k _ ↦ h k) n (Nat.lt_succ_self n),
    fun h n ↦ (hL (n + 1)).mpr (fun k _ ↦ h k) n (Nat.lt_succ_self n)⟩

private lemma cyl_singleton {α : Type*} {f g : α → α} {P : Set α} (F B : Fin 2 → Set α)
    (hFsub : ∀ b, F b ⊆ P) (i j : Fin 2) :
    {x ∈ P | (∀ r (hr : r < ([i] : List (Fin 2)).length), f^[r] x ∈ F [i][r]) ∧
      (∀ l (hl : l < ([j] : List (Fin 2)).length), g^[l] x ∈ B [j][l])} = F i ∩ B j := by
  ext x; refine ⟨fun ⟨_, hf, hb⟩ ↦
      ⟨by simpa using hf 0 Nat.zero_lt_one, by simpa using hb 0 Nat.zero_lt_one⟩,
    fun ⟨hi, hj⟩ ↦ ⟨hFsub i hi, fun r hr ↦ ?_, fun l hl ↦ ?_⟩⟩
  · obtain rfl : r = 0 := Nat.lt_one_iff.mp (by simpa using hr); simpa using hi
  · obtain rfl : l = 0 := Nat.lt_one_iff.mp (by simpa using hl); simpa using hj

private lemma image_proj_eq {α β : Type*} {π : α → β} {σ : β → α} {P : Set α} {Q : Set β}
    {A : Set α} {B : Set β} (hAsub : A ⊆ P) (hBsub : B ⊆ Q) (hsec : ∀ y ∈ Q, σ y ∈ P)
    (hπσ : ∀ y, π (σ y) = y) (hiff : ∀ x ∈ P, π x ∈ B ↔ x ∈ A) : π '' A = B := by
  ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hiff x (hAsub hx)).mpr hx,
    fun hy ↦ ⟨σ y, (hiff (σ y) (hsec y (hBsub hy))).mp (by rwa [hπσ]), hπσ y⟩⟩

private lemma image_conj_proj {α β : Type*} {π : α → β} {f : α → α} {g : β → β} {P : Set α}
    {A B : Set α} {A' B' : Set β} (hA : π '' A = A') (hB : π '' B = B') (hAsub : A ⊆ P)
    (hinter : ∀ x ∈ P, π (f x) = g (π x)) (hstep : f '' A = B) : g '' A' = B' := by
  rw [← hA, ← Set.image_comp, show (g ∘ π) '' A = (π ∘ f) '' A from
    Set.image_congr fun x hx ↦ (hinter x (hAsub hx)).symm, Set.image_comp, hstep, hB]

private lemma shift_counterexample {α : Type*} {f : α → α} {C : List (Fin 2) → List (Fin 2) → Set α}
    {A B : Set α} (hstep : f '' C [0, 1] [0] = C [1] [0, 0]) (hdisj : Disjoint A B)
    (hA : ∀ x ∈ C [1] [0, 0], x ∈ A) (hB : ∀ x ∈ C [] [1, 0, 0], x ∈ B)
    (hne : (C [1] [0, 0]).Nonempty) :
    Disjoint (f '' C [0, 1] [0]) (C [] [1, 0, 0]) ∧ (f '' C [0, 1] [0]).Nonempty ∧
      f '' C [0, 1] [0] ≠ C [] [1, 0, 0] := by
  rw [hstep]
  have hd : Disjoint (C [1] [0, 0]) (C [] [1, 0, 0]) :=
    Set.disjoint_left.mpr fun x hx0 hx1 ↦ Set.disjoint_left.mp hdisj (hA x hx0) (hB x hx1)
  exact ⟨hd, hne, fun heq ↦ let ⟨_, hx⟩ := hne; Set.disjoint_left.mp hd hx (heq ▸ hx)⟩

end Helpers

section HomogeneousCylinders

/-- The homogeneous forward branch domain $\tilde{\triangle}_b(N)$ for $b \in \mathrm{Fin}\,2$. -/
def extTriBranch (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  if b = 0 then extTriZero m N else extTriOne m N
theorem extTriBranch_def (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) :
    extTriBranch m N b = if b = 0 then extTriZero m N else extTriOne m N := (rfl)
@[simp, grind =] theorem extTriBranch_zero (m : ℕ) [NeZero m] (N : ℝ) :
    extTriBranch m N 0 = extTriZero m N := by rw [extTriBranch_def]; simp
@[simp, grind =] theorem extTriBranch_one (m : ℕ) [NeZero m] (N : ℝ) :
    extTriBranch m N 1 = extTriOne m N := by rw [extTriBranch_def]; simp

/-- The homogeneous backward branch codomain $\tilde{\nabla}_b(N)$ for $b \in \mathrm{Fin}\,2$. -/
def extNablaBranch (m : ℕ) (N : ℝ) (b : Fin 2) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  if b = 0 then extNablaZero m N else extNablaOne m N
theorem extNablaBranch_def (m : ℕ) (N : ℝ) (b : Fin 2) :
    extNablaBranch m N b = if b = 0 then extNablaZero m N else extNablaOne m N := (rfl)
@[simp, grind =] theorem extNablaBranch_zero (m : ℕ) (N : ℝ) :
    extNablaBranch m N 0 = extNablaZero m N := by rw [extNablaBranch_def]; simp
@[simp, grind =] theorem extNablaBranch_one (m : ℕ) (N : ℝ) :
    extNablaBranch m N 1 = extNablaOne m N := by rw [extNablaBranch_def]; simp

private lemma extTriBranch_sub {m : ℕ} [NeZero m] {N : ℝ} {b : Fin 2} :
    extTriBranch m N b ⊆ partSpace m N ∧ extTriBranch m N b ⊆ extTriZero m N ∪ extTriOne m N := by
  rcases fin_two_cases b with rfl | rfl
  · rw [extTriBranch_zero]; exact ⟨fun _ h ↦ h.1, Set.subset_union_left⟩
  · rw [extTriBranch_one]; exact ⟨fun _ h ↦ h.1, Set.subset_union_right⟩
private lemma extNablaBranch_sub {m : ℕ} {N : ℝ} {b : Fin 2} :
    extNablaBranch m N b ⊆ partSpace m N ∧
      extNablaBranch m N b ⊆ extNablaZero m N ∪ extNablaOne m N := by
  rcases fin_two_cases b with rfl | rfl
  · rw [extNablaBranch_zero]; exact ⟨fun _ h ↦ h.1, Set.subset_union_left⟩
  · rw [extNablaBranch_one]; exact ⟨fun _ h ↦ h.1, Set.subset_union_right⟩
private lemma extTriMap_mapsTo_branch {m : ℕ} [NeZero m] {N : ℝ} (b : Fin 2) :
    (∀ p ∈ extTriBranch m N b, extTriMap m p ∈ extNablaBranch m N b) ∧
      (∀ q ∈ extNablaBranch m N b, extTriMapInv m q ∈ extTriBranch m N b) := by
  rcases fin_two_cases b with rfl | rfl
  · simp only [extTriBranch_zero, extNablaBranch_zero]
    exact ⟨fun _ h ↦ extTriMap_eq_extTriStepZero_of_mem h ▸ extTriStepZero_mem_extNablaZero h,
      fun _ h ↦ extTriMapInv_eq_extTriStepZeroInv_of_mem h ▸ extTriStepZeroInv_mem_extTriZero h⟩
  · simp only [extTriBranch_one, extNablaBranch_one]
    exact ⟨fun _ h ↦ extTriMap_eq_extTriStepOne_of_mem h ▸ extTriStepOne_mem_extNablaOne h,
      fun _ h ↦ extTriMapInv_eq_extTriStepOneInv_of_mem h ▸ extTriStepOneInv_mem_extTriOne h⟩

/-- Homogeneous cylinder $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}} \subset
\mathcal{P}_m(N)$. -/
def extTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N |
    (∀ (r : ℕ) (hr : r < fwd.length), (extTriMap m)^[r] p ∈ extTriBranch m N fwd[r]) ∧
    (∀ (l : ℕ) (hl : l < bwd.length), (extTriMapInv m)^[l] p ∈ extNablaBranch m N bwd[l])}
theorem extTriCylinder_def (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    extTriCylinder m N fwd bwd = {p ∈ partSpace m N |
      (∀ (r : ℕ) (hr : r < fwd.length), (extTriMap m)^[r] p ∈ extTriBranch m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (extTriMapInv m)^[l] p ∈ extNablaBranch m N bwd[l])} := (rfl)
@[simp, grind =] theorem mem_extTriCylinder_iff {m : ℕ} [NeZero m] {N : ℝ}
    {fwd bwd : List (Fin 2)} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriCylinder m N fwd bwd ↔ p ∈ partSpace m N ∧
      (∀ (r : ℕ) (hr : r < fwd.length), (extTriMap m)^[r] p ∈ extTriBranch m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (extTriMapInv m)^[l] p ∈ extNablaBranch m N bwd[l]) := by rw [extTriCylinder_def]; rfl
@[simp] theorem extTriCylinder_nil_nil (m : ℕ) [NeZero m] (N : ℝ) :
    extTriCylinder m N [] [] = partSpace m N := by ext p; simp

/-- One-step image formula for homogeneous cylinders under $\tilde{T}$. -/
theorem image_extTriMap_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : Fin 2)
    (fwd bwd : List (Fin 2)) :
    extTriMap m '' extTriCylinder m N (a :: fwd) bwd = extTriCylinder m N fwd (a :: bwd) := by
  rw [extTriCylinder_def, extTriCylinder_def]
  exact cyl_image_shift (fun b ↦ (extTriMap_mapsTo_branch b).1)
    (fun b ↦ (extTriMap_mapsTo_branch b).2) (fun _ ↦ extTriBranch_sub.1)
    (fun _ ↦ extNablaBranch_sub.1) (fun _ _ h ↦ extTriMapInv_extTriMap (extTriBranch_sub.2 h))
    (fun _ _ h ↦ extTriMap_extTriMapInv (extNablaBranch_sub.2 h)) a fwd bwd
/-- One-step image formula for homogeneous cylinders under $\tilde{T}^{-1}$. -/
theorem image_extTriMapInv_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : Fin 2)
    (fwd bwd : List (Fin 2)) :
    extTriMapInv m '' extTriCylinder m N fwd (a :: bwd) = extTriCylinder m N (a :: fwd) bwd :=
  image_inv_of_image (image_extTriMap_extTriCylinder m N a fwd bwd) fun _ hp ↦
    extTriMapInv_extTriMap (extTriBranch_sub.2 ((mem_extTriCylinder_iff.mp hp).2.1 0 (by simp)))
/-- Multi-step cylinder shift formula for $\tilde{T}^k$ ($k \le \mathrm{fwd.length}$). -/
theorem image_iterate_extTriMap_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List (Fin 2)) {k : ℕ} (hk : k ≤ fwd.length) :
    (extTriMap m)^[k] '' extTriCylinder m N fwd bwd =
      extTriCylinder m N (fwd.drop k) ((fwd.take k).reverse ++ bwd) :=
  cyl_image_iterate (image_extTriMap_extTriCylinder m N) fwd bwd hk
/-- Multi-step inverse cylinder shift for $(\tilde{T}^{-1})^k$ ($k \le \mathrm{bwd.length}$). -/
theorem image_iterate_extTriMapInv_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List (Fin 2)) {k : ℕ} (hk : k ≤ bwd.length) :
    (extTriMapInv m)^[k] '' extTriCylinder m N fwd bwd =
      extTriCylinder m N ((bwd.take k).reverse ++ fwd) (bwd.drop k) :=
  cyl_image_iterate (C := fun b f ↦ extTriCylinder m N f b)
    (fun a b f ↦ image_extTriMapInv_extTriCylinder m N a f b) bwd fwd hk

/-- The bi-infinite orbit domain of $\tilde{T}$ in $\mathcal{P}_m(N)$. -/
def extTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ partSpace m N | (∀ n : ℕ, (extTriMap m)^[n] p ∈ extTriZero m N ∪ extTriOne m N) ∧
    (∀ n : ℕ, (extTriMapInv m)^[n] p ∈ extNablaZero m N ∪ extNablaOne m N)}
theorem extTriBiDomain_def (m : ℕ) [NeZero m] (N : ℝ) :
    extTriBiDomain m N = {p ∈ partSpace m N |
      (∀ n : ℕ, (extTriMap m)^[n] p ∈ extTriZero m N ∪ extTriOne m N) ∧
      (∀ n : ℕ, (extTriMapInv m)^[n] p ∈ extNablaZero m N ∪ extNablaOne m N)} := (rfl)
@[simp, grind =] theorem mem_extTriBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extTriBiDomain m N ↔ p ∈ partSpace m N ∧
      (∀ n : ℕ, (extTriMap m)^[n] p ∈ extTriZero m N ∪ extTriOne m N) ∧
      (∀ n : ℕ, (extTriMapInv m)^[n] p ∈ extNablaZero m N ∪ extNablaOne m N) := by
  rw [extTriBiDomain_def]; rfl
/-- `extTriMap m` preserves `extTriBiDomain m N`. -/
theorem extTriMap_mem_extTriBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extTriBiDomain m N) :
    extTriMap m p ∈ extTriBiDomain m N :=
  mem_extTriBiDomain_iff.mpr <| biDom_mem_shift (bijOn_extTriMap N).mapsTo
    (fun _ h ↦ h.elim (·.1) (·.1)) (fun _ ↦ extTriMapInv_extTriMap) (mem_extTriBiDomain_iff.mp hp)
/-- `extTriMapInv m` preserves `extTriBiDomain m N`. -/
theorem extTriMapInv_mem_extTriBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hq : q ∈ extTriBiDomain m N) :
    extTriMapInv m q ∈ extTriBiDomain m N := by
  have hq' := mem_extTriBiDomain_iff.mp hq
  have h := biDom_mem_shift (bijOn_extTriMapInv N).mapsTo (fun _ h ↦ h.elim (·.1) (·.1))
    (fun _ ↦ extTriMap_extTriMapInv) ⟨hq'.1, hq'.2.2, hq'.2.1⟩
  exact mem_extTriBiDomain_iff.mpr ⟨h.1, h.2.2, h.2.1⟩
/-- $\tilde{T}$ restricts to a bijection on `extTriBiDomain m N`. -/
theorem bijOn_extTriMap_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (extTriMap m) (extTriBiDomain m N) (extTriBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ extTriMap_mem_extTriBiDomain) (fun _ ↦ extTriMapInv_mem_extTriBiDomain)
    (fun _ h ↦ extTriMapInv_extTriMap ((mem_extTriBiDomain_iff.mp h).2.1 0))
    (fun _ h ↦ extTriMap_extTriMapInv ((mem_extTriBiDomain_iff.mp h).2.2 0))
/-- $\tilde{T}^{-1}$ restricts to a bijection on `extTriBiDomain m N`. -/
theorem bijOn_extTriMapInv_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (extTriMapInv m) (extTriBiDomain m N) (extTriBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ extTriMapInv_mem_extTriBiDomain) (fun _ ↦ extTriMap_mem_extTriBiDomain)
    (fun _ h ↦ extTriMap_extTriMapInv ((mem_extTriBiDomain_iff.mp h).2.2 0))
    (fun _ h ↦ extTriMapInv_extTriMap ((mem_extTriBiDomain_iff.mp h).2.1 0))

/-- The restriction of $\tilde{T}$ to `extTriBiDomain m N` as a self-equivalence. -/
noncomputable def extTriBiDomainEquiv (m : ℕ) [NeZero m] (N : ℝ) :
    extTriBiDomain m N ≃ extTriBiDomain m N where
  toFun p := ⟨extTriMap m p.1, extTriMap_mem_extTriBiDomain p.2⟩
  invFun q := ⟨extTriMapInv m q.1, extTriMapInv_mem_extTriBiDomain q.2⟩
  left_inv p := Subtype.ext (extTriMapInv_extTriMap ((mem_extTriBiDomain_iff.mp p.2).2.1 0))
  right_inv q := Subtype.ext (extTriMap_extTriMapInv ((mem_extTriBiDomain_iff.mp q.2).2.2 0))
@[simp, grind =] theorem extTriBiDomainEquiv_apply (m : ℕ) [NeZero m] (N : ℝ)
    (p : extTriBiDomain m N) :
    (extTriBiDomainEquiv m N p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) = extTriMap m p.1 := (rfl)
@[simp, grind =] theorem extTriBiDomainEquiv_symm_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : extTriBiDomain m N) :
    ((extTriBiDomainEquiv m N).symm q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =
      extTriMapInv m q.1 := (rfl)

/-- Preimage of a homogeneous cylinder with nonempty backward word on `extTriBiDomain m N`. -/
theorem preimage_extTriMap_extTriCylinder_cons_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : Fin 2) (fwd bwd : List (Fin 2)) :
    extTriBiDomain m N ∩ extTriMap m ⁻¹' extTriCylinder m N fwd (a :: bwd) =
      extTriBiDomain m N ∩ extTriCylinder m N (a :: fwd) bwd :=
  cyl_preimage_cons (image_extTriMap_extTriCylinder m N a fwd bwd)
    (image_extTriMapInv_extTriCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_extTriBiDomain_iff.mp hbi).2.1 0) (fun _ ↦ extTriMapInv_extTriMap)
/-- Preimage of a forward-only homogeneous cylinder on `extTriBiDomain m N`. -/
theorem preimage_extTriMap_extTriCylinder_nil_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (fwd : List (Fin 2)) :
    extTriBiDomain m N ∩ extTriMap m ⁻¹' extTriCylinder m N fwd [] =
      extTriBiDomain m N ∩
        (extTriCylinder m N (0 :: fwd) [] ∪ extTriCylinder m N (1 :: fwd) []) := by
  ext p; refine ⟨fun ⟨hd, hfp⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hp⟩ ↦ ⟨hd, ?_⟩⟩
  · have hadd : ∀ a, p ∈ extTriBranch m N a → p ∈ extTriCylinder m N (a :: fwd) [] := fun a ha ↦
      have hf' := mem_extTriCylinder_iff.mp hfp
      ((Set.ext_iff.mp (preimage_extTriMap_extTriCylinder_cons_bwd m N a fwd []) p).mp
        ⟨hd, mem_extTriCylinder_iff.mpr ⟨hf'.1, hf'.2.1, fun l hl ↦ by
          obtain rfl : l = 0 := Nat.lt_one_iff.mp (by simpa using hl)
          simpa using (extTriMap_mapsTo_branch a).1 p ha⟩⟩).2
    exact ((mem_extTriBiDomain_iff.mp hd).2.1 0).imp (fun h ↦ hadd 0 (by simpa using h))
      (fun h ↦ hadd 1 (by simpa using h))
  · have hdrop : ∀ a, p ∈ extTriCylinder m N (a :: fwd) [] →
        extTriMap m p ∈ extTriCylinder m N fwd [] := fun a ha ↦
      mem_extTriCylinder_iff.mpr ⟨(mem_extTriBiDomain_iff.mp (extTriMap_mem_extTriBiDomain hd)).1,
        fun r hr ↦ by rw [← Function.iterate_succ_apply]
                      exact (mem_extTriCylinder_iff.mp ha).2.1 (r + 1) (Nat.succ_lt_succ hr),
        fun _ hl ↦ (Nat.not_lt_zero _ hl).elim⟩
    exact hp.elim (hdrop 0) (hdrop 1)
/-- Preimage of a cylinder with nonempty forward word under $\tilde{T}^{-1}$ on
`extTriBiDomain m N`. -/
theorem preimage_extTriMapInv_extTriCylinder_cons_fwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : Fin 2) (fwd bwd : List (Fin 2)) :
    extTriBiDomain m N ∩ extTriMapInv m ⁻¹' extTriCylinder m N (a :: fwd) bwd =
      extTriBiDomain m N ∩ extTriCylinder m N fwd (a :: bwd) :=
  cyl_preimage_cons (image_extTriMapInv_extTriCylinder m N a fwd bwd)
    (image_extTriMap_extTriCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_extTriBiDomain_iff.mp hbi).2.2 0) (fun _ ↦ extTriMap_extTriMapInv)

/-- On `extTriFwdDomain m N`, forward extended cylinders correspond to base cylinders. -/
theorem mem_extTriCylinder_ofFn_nil_iff {m : ℕ} [NeZero m] {N : ℝ} {n : ℕ}
    {w : Fin (n + 1) → Fin 2} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)}
    (hp : p ∈ extTriFwdDomain m N) :
    p ∈ extTriCylinder m N (List.ofFn w) [] ↔ p.1 ∈ triCylinder m n w := by
  have hpart : ∀ r, (extTriMap m)^[r] p ∈ partSpace m N := fun r ↦ by
    induction r with
    | zero => exact hp.1
    | succ r ih => rw [Function.iterate_succ_apply']; exact extTriMap_mem_partSpace ih (hp.2 r)
  rw [mem_extTriCylinder_iff, mem_triCylinder_iff]
  refine ⟨fun ⟨_, hf, _⟩ ↦ ⟨(mem_extTriFwdDomain_iff_fst_mem_triDomain.mp hp).2, fun k ↦ ?_⟩,
    fun ⟨_, ht⟩ ↦ ⟨hp.1, fun r hr ↦ ?_, fun _ hl ↦ by simp at hl⟩⟩
  · have hm := hf k.val (by rw [List.length_ofFn]; exact k.isLt)
    rw [List.getElem_ofFn, Fin.eta] at hm
    rcases fin_two_cases (w k) with hw | hw <;> rw [hw] at hm ⊢ <;> rw [← fst_iterate_extTriMap]
    · rw [ite_eq_left_iff.mpr (by tauto)]; exact (extTriBranch_zero m N ▸ hm).2
    · rw [ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim)]; exact (extTriBranch_one m N ▸ hm).2
  · have hr' : r < n + 1 := by simpa using hr
    have hm := ht ⟨r, hr'⟩; rw [List.getElem_ofFn]; rw [← fst_iterate_extTriMap] at hm
    rcases fin_two_cases (w ⟨r, hr'⟩) with hw | hw <;> rw [hw] at hm ⊢ <;>
      [rw [extTriBranch_zero]; rw [extTriBranch_one]] <;> exact ⟨hpart r, by simpa using hm⟩

/-- The Teichmüller flow commutes with `extTriMapInv m`. -/
theorem teichFlow_extTriMapInv {m : ℕ} [NeZero m] (s : ℝ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    teichFlow m s (extTriMapInv m p) = extTriMapInv m (teichFlow m s p) := by
  classical
  have hcond : (teichFlow m s p).2 (Fin.last m) < (teichFlow m s p).2 0 ↔
      p.2 (Fin.last m) < p.2 0 := by
    simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_iff_right₀ (Real.exp_pos (-s))
  simp only [extTriMapInv_def, hcond]; split_ifs
  · refine Prod.ext (funext fun i ↦ Fin.cases (by simp [mul_add]) (fun _ ↦ by simp) i)
      (funext fun i ↦ Fin.cases (by simp) (fun j ↦ ?_) i)
    simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul, extTriStepZeroInv_snd_succ]
    split_ifs <;> ring
  · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [teichFlow_fst, Pi.smul_apply, smul_eq_mul, extTriStepOneInv_fst_apply]
      split_ifs <;> ring
    · simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul, extTriStepOneInv_snd_apply]
      split_ifs <;> ring

/-- Non-vacuity: `extTriBiDomain m N` is nonempty for $m \ge 1$ and $N > 0$ (Teichmüller-flow
eigenvector of $\tilde{T}_0$). -/
theorem nonempty_extTriBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (extTriBiDomain m N).Nonempty := by
  let f : ℝ → ℝ := fun x ↦ x ^ (m + 1) + x - 1
  obtain ⟨r, ⟨hr0', hr1'⟩, hr0eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : ContinuousOn f (Set.Icc 0 1)) (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by simp [f])
  have hr_pos : 0 < r := lt_of_le_of_ne hr0' fun h ↦ by simp [f, ← h] at hr0eq
  have hr_lt1 : r < 1 := lt_of_le_of_ne hr1' fun h ↦ by simp [f, h] at hr0eq
  have hr_eq : r ^ (m + 1) + r = 1 := sub_eq_zero.mp hr0eq
  let lam : Fin (m + 1) → ℝ := fun i ↦ r ^ i.val
  have hlam : lam ∈ triConeZero m := by
    rw [mem_triConeZero_iff, mem_triCone_iff_succ]
    have hpow : r ^ (m + 1) < r ^ m :=
      pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (Nat.lt_succ_self m)
    exact ⟨⟨fun i ↦ pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (Nat.lt_succ_self i.val),
      pow_pos hr_pos m⟩, by dsimp [lam]; simp only [pow_zero, val_idx1, pow_one]; linarith⟩
  have htri_eig : triStepZero m lam = r • lam := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [triStepZero_last, Pi.smul_apply, smul_eq_mul]; dsimp [lam]
      simp only [pow_zero, val_idx1, pow_one]; rw [pow_succ'] at hr_eq; linarith
    · rw [triStepZero_castSucc, Pi.smul_apply, smul_eq_mul]; dsimp [lam]; simp only [pow_succ']
  let k0 : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 else r ^ (m + 1 - i.val)
  have hk0_pos : ∀ i, 0 < k0 i := fun i ↦ by dsimp [k0]; split_ifs <;> positivity
  have hk0_last : k0 (Fin.last m) = r := by
    simp [k0, show Fin.last m ≠ 0 from by simp [Fin.ext_iff, NeZero.ne m]]
  have hk0_eig : (extTriStepZero m (lam, k0)).2 = r⁻¹ • k0 := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [extTriStepZero_snd_last, Pi.smul_apply, smul_eq_mul, hk0_last, inv_mul_cancel₀ hr_pos.ne']
      simp [k0]
    · rw [extTriStepZero_snd_castSucc, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = 0
      · subst hj
        have hidx : k0 (idx1 m) = r ^ m := by
          simp only [k0, idx1_ne_zero, ite_false, val_idx1, Nat.add_sub_cancel]
        simp only [ite_true, Fin.castSucc_zero', hidx, show k0 0 = 1 from by simp [k0], mul_one]
        exact eq_inv_of_mul_eq_one_right (by rw [mul_add, mul_one, ← pow_succ']; linarith)
      · have hjc : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
        have hsub : m + 1 - j.val = (m + 1 - (j.val + 1)) + 1 := by omega
        simp only [hj, ite_false, k0, Fin.succ_ne_zero, hjc, Fin.val_succ, Fin.val_castSucc, hsub,
          pow_succ', ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  let S : ℝ := ∑ i, lam i * k0 i
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ ↦ mul_pos (triCone_pos hlam.1 i) (hk0_pos i)) Finset.univ_nonempty
  let c : ℝ := N / S; have hc : 0 < c := div_pos hN hS
  let p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (lam, c • k0)
  have hp_part : p ∈ partSpace m N := ⟨hlam.1, fun i ↦ mul_pos hc (hk0_pos i), by
    have hs : ∑ i, lam i * (c • k0) i = c * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply]; ring
    exact hs.trans (div_mul_cancel₀ N hS.ne')⟩
  have hp_nab0 : p ∈ extNablaZero m N := ⟨hp_part, by
    change c * k0 (Fin.last m) < c * k0 0; rw [hk0_last, show k0 0 = 1 from by simp [k0]]
    exact mul_lt_mul_of_pos_left hr_lt1 hc⟩
  let s : ℝ := Real.log r
  have hstep : extTriStepZero m p = teichFlow m s p := by
    refine Prod.ext (by rw [extTriStepZero_fst, teichFlow_fst, Real.exp_log hr_pos]; exact htri_eig)
      (funext fun i ↦ ?_)
    have hsc : (extTriStepZero m (lam, c • k0)).2 i = c * (extTriStepZero m (lam, k0)).2 i := by
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      simp only [extTriStepZero_snd_castSucc, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    change (extTriStepZero m (lam, c • k0)).2 i = Real.exp (-s) * (c * k0 i)
    rw [hsc, hk0_eig, Real.exp_neg, Real.exp_log hr_pos]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmap : extTriMap m p = teichFlow m s p :=
    (extTriMap_eq_extTriStepZero_of_mem ⟨hp_part, hlam⟩).trans hstep
  have hmapInv : extTriMapInv m p = teichFlow m (-s) p := by
    rw [extTriMapInv_eq_extTriStepZeroInv_of_mem hp_nab0]
    have hb : extTriStepZero m (teichFlow m (-s) p) = p := by
      rw [← teichFlow_extTriStepZero, hstep, ← teichFlow_add, neg_add_cancel, teichFlow_zero]
    simpa using congrArg (extTriStepZeroInv m) hb.symm
  have horb : ∀ {g : _ → _} {t : ℝ}, (∀ u q, teichFlow m u (g q) = g (teichFlow m u q)) →
      g p = teichFlow m t p → ∀ n : ℕ, g^[n] p = teichFlow m ((n : ℝ) * t) p := fun hc hg n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply', ih, ← hc, hg, ← teichFlow_add]; push_cast; ring_nf
  refine ⟨p, mem_extTriBiDomain_iff.mpr ⟨hp_part, fun n ↦ Or.inl ?_, fun n ↦ Or.inl ?_⟩⟩
  · rw [horb (fun u q ↦ teichFlow_extTriMap u q) hmap n]
    refine ⟨teichFlow_mem_partSpace hp_part, smul_mem_triCone (Real.exp_pos _) hlam.1, ?_⟩
    simp only [teichFlow_fst, Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_lt_mul_of_pos_left hlam.2 (Real.exp_pos _)
  · rw [horb teichFlow_extTriMapInv hmapInv n]; refine ⟨teichFlow_mem_partSpace hp_part, ?_⟩
    simp only [teichFlow_snd, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left hp_nab0.2 (Real.exp_pos _)

/-- Non-vacuity: every homogeneous cylinder `extTriCylinder m N fwd bwd` is nonempty ($N > 0$). -/
theorem nonempty_extTriCylinder (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) (fwd bwd : List (Fin 2)) :
    (extTriCylinder m N fwd bwd).Nonempty := by
  let u : List (Fin 2) := bwd.reverse ++ fwd
  cases hu : u.length with
  | zero =>
      have hnil := List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hu)
      have hb : bwd = [] := by simpa using hnil.1
      subst hb; rw [hnil.2]; simpa using nonempty_partSpace m hN
  | succ n =>
      let w : Fin (n + 1) → Fin 2 := fun i ↦ u[i.val]'(hu.symm ▸ i.isLt)
      have hofFn : List.ofFn w = u :=
        List.ext_getElem (by simp [hu]) fun _ _ _ ↦ by simp only [List.getElem_ofFn, w]
      obtain ⟨lam, hlam⟩ := nonempty_triCylinder (m := m) n w
      let S : ℝ := ∑ i, lam i
      have hS : 0 < S := Finset.sum_pos (fun i _ ↦ triCone_pos hlam.1.1 i) Finset.univ_nonempty
      have hp_part : (lam, fun _ ↦ N / S) ∈ partSpace m N := ⟨hlam.1.1, fun _ ↦ div_pos hN hS, by
        simp_rw [← Finset.sum_mul]; exact mul_div_cancel₀ N hS.ne'⟩
      have hp_cyl : (lam, fun _ ↦ N / S) ∈ extTriCylinder m N u [] :=
        hofFn ▸ (mem_extTriCylinder_ofFn_nil_iff
          (mem_extTriFwdDomain_iff_fst_mem_triDomain.mpr ⟨hp_part, hlam.1⟩)).mpr hlam
      have hshift := image_iterate_extTriMap_extTriCylinder m N u [] (k := bwd.length) (by simp [u])
      rw [show u.drop bwd.length = fwd by simp [u],
        show (u.take bwd.length).reverse ++ [] = bwd by simp [u]] at hshift
      exact ⟨(extTriMap m)^[bwd.length] (lam, fun _ ↦ N / S), hshift ▸ ⟨_, hp_cyl, rfl⟩⟩

end HomogeneousCylinders

section AffineCylinders

/-- The affine forward branch domain $\tilde{\triangle}_b^A(N)$ for $b \in \mathrm{Fin}\,2$. -/
def affineTriBranch (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  if b = 0 then affineTriZero m N else affineTriOne m N
theorem affineTriBranch_def (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) :
    affineTriBranch m N b = if b = 0 then affineTriZero m N else affineTriOne m N := (rfl)
@[simp, grind =] theorem affineTriBranch_zero (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriBranch m N 0 = affineTriZero m N := by rw [affineTriBranch_def]; simp
@[simp, grind =] theorem affineTriBranch_one (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriBranch m N 1 = affineTriOne m N := by rw [affineTriBranch_def]; simp

/-- The affine backward branch codomain $\tilde{\nabla}_b^A(N)$ for $b \in \mathrm{Fin}\,2$. -/
def affineNablaBranch (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  if b = 0 then affineNablaZero m N else affineNablaOne m N
theorem affineNablaBranch_def (m : ℕ) [NeZero m] (N : ℝ) (b : Fin 2) :
    affineNablaBranch m N b = if b = 0 then affineNablaZero m N else affineNablaOne m N := (rfl)
@[simp, grind =] theorem affineNablaBranch_zero (m : ℕ) [NeZero m] (N : ℝ) :
    affineNablaBranch m N 0 = affineNablaZero m N := by rw [affineNablaBranch_def]; simp
@[simp, grind =] theorem affineNablaBranch_one (m : ℕ) [NeZero m] (N : ℝ) :
    affineNablaBranch m N 1 = affineNablaOne m N := by rw [affineNablaBranch_def]; simp

/-- Intertwining $\pi \circ \tilde{T}^{-1} = (\tilde{T}^A)^{-1} \circ \pi$ on $\mathcal{P}_m(N)$. -/
theorem affineProj_extTriMapInv {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m (extTriMapInv m p) = affineTriMapInv m N (affineProj m p) := by
  classical
  have hcomm : affineProj m (extTriMapInv m p) =
      affineProj m (extTriMapInv m (affineSection m N (affineProj m p))) := by
    rw [affineSection_affineProj hp, teichNorm_eq_teichFlow_neg_log (triCone_pos hp.1 0),
      ← teichFlow_extTriMapInv, affineProj_teichFlow]
  rw [hcomm, extTriMapInv_def, affineTriMapInv_def]
  have hcond : (affineSection m N (affineProj m p)).2 (Fin.last m) <
      (affineSection m N (affineProj m p)).2 0 ↔
      (affineProj m p).2 (affineIdxLast m) <
        N - ∑ i, (affineProj m p).1 i * (affineProj m p).2 i := by simp [← Fin.succ_affineIdxLast]
  simp only [hcond]; split_ifs
  · exact (affineStepZeroInv_eq N (affineProj m p)).symm
  · exact (affineStepOneInv_eq N (affineProj m p)).symm

/-- Affine cylinder $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}}^A \subset
\tilde{\triangle}_m^A(N)$. -/
def affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N |
    (∀ (r : ℕ) (hr : r < fwd.length), (affineTriMap m N)^[r] q ∈ affineTriBranch m N fwd[r]) ∧
    (∀ (l : ℕ) (hl : l < bwd.length), (affineTriMapInv m N)^[l] q ∈ affineNablaBranch m N bwd[l])}
theorem affineTriCylinder_def (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    affineTriCylinder m N fwd bwd = {q ∈ affinePartSpace m N |
      (∀ (r : ℕ) (hr : r < fwd.length), (affineTriMap m N)^[r] q ∈ affineTriBranch m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (affineTriMapInv m N)^[l] q ∈ affineNablaBranch m N bwd[l])} := (rfl)
@[simp, grind =] theorem mem_affineTriCylinder_iff {m : ℕ} [NeZero m] {N : ℝ}
    {fwd bwd : List (Fin 2)} {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineTriCylinder m N fwd bwd ↔ q ∈ affinePartSpace m N ∧
      (∀ (r : ℕ) (hr : r < fwd.length), (affineTriMap m N)^[r] q ∈ affineTriBranch m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (affineTriMapInv m N)^[l] q ∈ affineNablaBranch m N bwd[l]) := by
  rw [affineTriCylinder_def]; rfl
@[simp] theorem affineTriCylinder_nil_nil (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinder m N [] [] = affinePartSpace m N := by ext q; simp

/-- Exact projection correspondence for cylinders on $\mathcal{P}_m(N)$. -/
theorem affineProj_mem_affineTriCylinder_iff {m : ℕ} [NeZero m] {N : ℝ} {fwd bwd : List (Fin 2)}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineTriCylinder m N fwd bwd ↔ p ∈ extTriCylinder m N fwd bwd := by
  rw [mem_affineTriCylinder_iff, mem_extTriCylinder_iff]
  simp only [affineProj_mem_affinePartSpace hp, hp, true_and]
  exact and_congr
    (proj_iterate_pullback (π := affineProj m) (f := extTriMap m) (g := affineTriMap m N)
      (P := partSpace m N) (L := fwd.length) (U := fun k hk ↦ extTriBranch m N fwd[k])
      (V := fun k hk ↦ affineTriBranch m N fwd[k]) (fun _ hy ↦ affineProj_extTriMap hy)
      (fun k hk _ hy ↦ by rcases fin_two_cases fwd[k] with h | h <;>
        simp [h, affineProj_mem_affineTriZero_iff hy, affineProj_mem_affineTriOne_iff hy])
      (fun _ _ _ hy ↦ extNablaBranch_sub.1 ((extTriMap_mapsTo_branch _).1 _ hy)) hp)
    (proj_iterate_pullback (π := affineProj m) (f := extTriMapInv m) (g := affineTriMapInv m N)
      (P := partSpace m N) (L := bwd.length) (U := fun k hk ↦ extNablaBranch m N bwd[k])
      (V := fun k hk ↦ affineNablaBranch m N bwd[k]) (fun _ hy ↦ affineProj_extTriMapInv hy)
      (fun k hk _ hy ↦ by rcases fin_two_cases bwd[k] with h | h <;>
        simp [h, affineProj_mem_affineNablaZero_iff hy, affineProj_mem_affineNablaOne_iff hy])
      (fun _ _ _ hy ↦ extTriBranch_sub.1 ((extTriMap_mapsTo_branch _).2 _ hy)) hp)
/-- The projection $\pi$ maps every homogeneous cylinder onto its affine counterpart. -/
theorem image_affineProj_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    affineProj m '' extTriCylinder m N fwd bwd = affineTriCylinder m N fwd bwd :=
  image_proj_eq (fun _ h ↦ (mem_extTriCylinder_iff.mp h).1)
    (fun _ h ↦ (mem_affineTriCylinder_iff.mp h).1) (fun _ h ↦ affineSection_mem_partSpace h)
    (affineProj_affineSection N) (fun _ hp ↦ affineProj_mem_affineTriCylinder_iff hp)
/-- One-step image formula for affine cylinders under $\tilde{T}^A$. -/
theorem image_affineTriMap_affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : Fin 2)
    (fwd bwd : List (Fin 2)) :
    affineTriMap m N '' affineTriCylinder m N (a :: fwd) bwd =
      affineTriCylinder m N fwd (a :: bwd) :=
  image_conj_proj (image_affineProj_extTriCylinder m N _ _)
    (image_affineProj_extTriCylinder m N _ _) (fun _ h ↦ (mem_extTriCylinder_iff.mp h).1)
    (fun _ hp ↦ affineProj_extTriMap hp) (image_extTriMap_extTriCylinder m N a fwd bwd)
/-- One-step image formula for affine cylinders under $(\tilde{T}^A)^{-1}$. -/
theorem image_affineTriMapInv_affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : Fin 2)
    (fwd bwd : List (Fin 2)) :
    affineTriMapInv m N '' affineTriCylinder m N fwd (a :: bwd) =
      affineTriCylinder m N (a :: fwd) bwd :=
  image_conj_proj (image_affineProj_extTriCylinder m N _ _)
    (image_affineProj_extTriCylinder m N _ _) (fun _ h ↦ (mem_extTriCylinder_iff.mp h).1)
    (fun _ hp ↦ affineProj_extTriMapInv hp) (image_extTriMapInv_extTriCylinder m N a fwd bwd)
/-- Multi-step affine cylinder shift formula for $(\tilde{T}^A)^k$ ($k \le \mathrm{fwd.length}$). -/
theorem image_iterate_affineTriMap_affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List (Fin 2)) {k : ℕ} (hk : k ≤ fwd.length) :
    (affineTriMap m N)^[k] '' affineTriCylinder m N fwd bwd =
      affineTriCylinder m N (fwd.drop k) ((fwd.take k).reverse ++ bwd) :=
  cyl_image_iterate (image_affineTriMap_affineTriCylinder m N) fwd bwd hk
/-- Multi-step inverse affine shift for $((\tilde{T}^A)^{-1})^k$ ($k \le \mathrm{bwd.length}$). -/
theorem image_iterate_affineTriMapInv_affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List (Fin 2)) {k : ℕ} (hk : k ≤ bwd.length) :
    (affineTriMapInv m N)^[k] '' affineTriCylinder m N fwd bwd =
      affineTriCylinder m N ((bwd.take k).reverse ++ fwd) (bwd.drop k) :=
  cyl_image_iterate (C := fun b f ↦ affineTriCylinder m N f b)
    (fun a b f ↦ image_affineTriMapInv_affineTriCylinder m N a f b) bwd fwd hk

/-- The bi-infinite orbit domain of $\tilde{T}^A$ in $\tilde{\triangle}_m^A(N)$. -/
def affineTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affinePartSpace m N |
    (∀ n : ℕ, (affineTriMap m N)^[n] q ∈ affineTriZero m N ∪ affineTriOne m N) ∧
    (∀ n : ℕ, (affineTriMapInv m N)^[n] q ∈ affineNablaZero m N ∪ affineNablaOne m N)}
theorem affineTriBiDomain_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriBiDomain m N = {q ∈ affinePartSpace m N |
      (∀ n : ℕ, (affineTriMap m N)^[n] q ∈ affineTriZero m N ∪ affineTriOne m N) ∧
      (∀ n : ℕ, (affineTriMapInv m N)^[n] q ∈ affineNablaZero m N ∪ affineNablaOne m N)} := (rfl)
@[simp, grind =] theorem mem_affineTriBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineTriBiDomain m N ↔ q ∈ affinePartSpace m N ∧
      (∀ n : ℕ, (affineTriMap m N)^[n] q ∈ affineTriZero m N ∪ affineTriOne m N) ∧
      (∀ n : ℕ, (affineTriMapInv m N)^[n] q ∈ affineNablaZero m N ∪ affineNablaOne m N) := by
  rw [affineTriBiDomain_def]; rfl
/-- Exact projection correspondence for bi-infinite orbit domains on $\mathcal{P}_m(N)$. -/
theorem affineProj_mem_affineTriBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineTriBiDomain m N ↔ p ∈ extTriBiDomain m N := by
  rw [mem_affineTriBiDomain_iff, mem_extTriBiDomain_iff]
  simp only [affineProj_mem_affinePartSpace hp, hp, true_and]
  exact and_congr
    (proj_iterate_pullback_all (fun _ hy ↦ affineProj_extTriMap hy)
      (fun _ hy ↦ by simp only [Set.mem_union, affineProj_mem_affineTriZero_iff hy,
        affineProj_mem_affineTriOne_iff hy])
      (fun _ hy ↦ ((bijOn_extTriMap N).mapsTo hy).elim (·.1) (·.1)) hp)
    (proj_iterate_pullback_all (fun _ hy ↦ affineProj_extTriMapInv hy)
      (fun _ hy ↦ by simp only [Set.mem_union, affineProj_mem_affineNablaZero_iff hy,
        affineProj_mem_affineNablaOne_iff hy])
      (fun _ hy ↦ ((bijOn_extTriMapInv N).mapsTo hy).elim (·.1) (·.1)) hp)
/-- The affine projection $\pi$ maps `extTriBiDomain m N` onto `affineTriBiDomain m N`. -/
theorem image_affineProj_extTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    affineProj m '' extTriBiDomain m N = affineTriBiDomain m N :=
  image_proj_eq (fun _ h ↦ (mem_extTriBiDomain_iff.mp h).1)
    (fun _ h ↦ (mem_affineTriBiDomain_iff.mp h).1) (fun _ h ↦ affineSection_mem_partSpace h)
    (affineProj_affineSection N) (fun _ hp ↦ affineProj_mem_affineTriBiDomain_iff hp)
/-- `affineTriMap m N` preserves `affineTriBiDomain m N`. -/
theorem affineTriMap_mem_affineTriBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriBiDomain m N) :
    affineTriMap m N q ∈ affineTriBiDomain m N := by
  obtain ⟨p, hp, rfl⟩ := image_affineProj_extTriBiDomain m N ▸ hq
  rw [← affineProj_extTriMap (mem_extTriBiDomain_iff.mp hp).1]
  have hp' := extTriMap_mem_extTriBiDomain hp
  exact (affineProj_mem_affineTriBiDomain_iff (mem_extTriBiDomain_iff.mp hp').1).mpr hp'
/-- `affineTriMapInv m N` preserves `affineTriBiDomain m N`. -/
theorem affineTriMapInv_mem_affineTriBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineTriBiDomain m N) :
    affineTriMapInv m N q ∈ affineTriBiDomain m N := by
  obtain ⟨p, hp, rfl⟩ := image_affineProj_extTriBiDomain m N ▸ hq
  rw [← affineProj_extTriMapInv (mem_extTriBiDomain_iff.mp hp).1]
  have hp' := extTriMapInv_mem_extTriBiDomain hp
  exact (affineProj_mem_affineTriBiDomain_iff (mem_extTriBiDomain_iff.mp hp').1).mpr hp'
/-- $\tilde{T}^A$ restricts to a bijection on `affineTriBiDomain m N`. -/
theorem bijOn_affineTriMap_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (affineTriMap m N) (affineTriBiDomain m N) (affineTriBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ affineTriMap_mem_affineTriBiDomain)
    (fun _ ↦ affineTriMapInv_mem_affineTriBiDomain)
    (fun _ h ↦ affineTriMapInv_affineTriMap ((mem_affineTriBiDomain_iff.mp h).2.1 0))
    (fun _ h ↦ affineTriMap_affineTriMapInv ((mem_affineTriBiDomain_iff.mp h).2.2 0))
/-- $(\tilde{T}^A)^{-1}$ restricts to a bijection on `affineTriBiDomain m N`. -/
theorem bijOn_affineTriMapInv_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (affineTriMapInv m N) (affineTriBiDomain m N) (affineTriBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ affineTriMapInv_mem_affineTriBiDomain)
    (fun _ ↦ affineTriMap_mem_affineTriBiDomain)
    (fun _ h ↦ affineTriMap_affineTriMapInv ((mem_affineTriBiDomain_iff.mp h).2.2 0))
    (fun _ h ↦ affineTriMapInv_affineTriMap ((mem_affineTriBiDomain_iff.mp h).2.1 0))

/-- The restriction of $\tilde{T}^A$ to `affineTriBiDomain m N` as a self-equivalence. -/
noncomputable def affineTriBiDomainEquiv (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriBiDomain m N ≃ affineTriBiDomain m N where
  toFun q := ⟨affineTriMap m N q.1, affineTriMap_mem_affineTriBiDomain q.2⟩
  invFun q := ⟨affineTriMapInv m N q.1, affineTriMapInv_mem_affineTriBiDomain q.2⟩
  left_inv q :=
    Subtype.ext (affineTriMapInv_affineTriMap ((mem_affineTriBiDomain_iff.mp q.2).2.1 0))
  right_inv q :=
    Subtype.ext (affineTriMap_affineTriMapInv ((mem_affineTriBiDomain_iff.mp q.2).2.2 0))
@[simp, grind =] theorem affineTriBiDomainEquiv_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : affineTriBiDomain m N) :
    (affineTriBiDomainEquiv m N q : (Fin m → ℝ) × (Fin m → ℝ)) = affineTriMap m N q.1 := (rfl)
@[simp, grind =] theorem affineTriBiDomainEquiv_symm_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : affineTriBiDomain m N) :
    ((affineTriBiDomainEquiv m N).symm q : (Fin m → ℝ) × (Fin m → ℝ)) =
      affineTriMapInv m N q.1 := (rfl)

/-- Preimage of an affine cylinder with nonempty backward word on `affineTriBiDomain m N`. -/
theorem preimage_affineTriMap_affineTriCylinder_cons_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : Fin 2) (fwd bwd : List (Fin 2)) :
    affineTriBiDomain m N ∩ affineTriMap m N ⁻¹' affineTriCylinder m N fwd (a :: bwd) =
      affineTriBiDomain m N ∩ affineTriCylinder m N (a :: fwd) bwd :=
  cyl_preimage_cons (image_affineTriMap_affineTriCylinder m N a fwd bwd)
    (image_affineTriMapInv_affineTriCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_affineTriBiDomain_iff.mp hbi).2.1 0) (fun _ ↦ affineTriMapInv_affineTriMap)
/-- Preimage of a forward-only affine cylinder on `affineTriBiDomain m N`. -/
theorem preimage_affineTriMap_affineTriCylinder_nil_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (fwd : List (Fin 2)) :
    affineTriBiDomain m N ∩ affineTriMap m N ⁻¹' affineTriCylinder m N fwd [] =
      affineTriBiDomain m N ∩
        (affineTriCylinder m N (0 :: fwd) [] ∪ affineTriCylinder m N (1 :: fwd) []) := by
  ext q; refine ⟨fun ⟨hd, hfq⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, hq⟩ ↦ ⟨hd, ?_⟩⟩ <;>
  · obtain ⟨p, hp, rfl⟩ := image_affineProj_extTriBiDomain m N ▸ hd
    have hpp := (mem_extTriBiDomain_iff.mp hp).1
    have hfp := (mem_extTriBiDomain_iff.mp (extTriMap_mem_extTriBiDomain hp)).1
    have hpre := Set.ext_iff.mp (preimage_extTriMap_extTriCylinder_nil_bwd m N fwd) p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, ← affineProj_extTriMap hpp,
      affineProj_mem_affineTriCylinder_iff hfp, affineProj_mem_affineTriCylinder_iff hpp] at *
    tauto
/-- Preimage of an affine cylinder with nonempty forward word under $(\tilde{T}^A)^{-1}$. -/
theorem preimage_affineTriMapInv_affineTriCylinder_cons_fwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : Fin 2) (fwd bwd : List (Fin 2)) :
    affineTriBiDomain m N ∩ affineTriMapInv m N ⁻¹' affineTriCylinder m N (a :: fwd) bwd =
      affineTriBiDomain m N ∩ affineTriCylinder m N fwd (a :: bwd) :=
  cyl_preimage_cons (image_affineTriMapInv_affineTriCylinder m N a fwd bwd)
    (image_affineTriMap_affineTriCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_affineTriBiDomain_iff.mp hbi).2.2 0) (fun _ ↦ affineTriMap_affineTriMapInv)

/-- Non-vacuity: `affineTriBiDomain m N` is nonempty whenever $m \ge 1$ and $N > 0$. -/
theorem nonempty_affineTriBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (affineTriBiDomain m N).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_extTriBiDomain m hN
  exact ⟨affineProj m p,
    (affineProj_mem_affineTriBiDomain_iff (mem_extTriBiDomain_iff.mp hp).1).mpr hp⟩
/-- Non-vacuity: every affine cylinder `affineTriCylinder m N fwd bwd` is nonempty ($N > 0$). -/
theorem nonempty_affineTriCylinder (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N)
    (fwd bwd : List (Fin 2)) : (affineTriCylinder m N fwd bwd).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_extTriCylinder m hN fwd bwd
  exact ⟨affineProj m p,
    (affineProj_mem_affineTriCylinder_iff (mem_extTriCylinder_iff.mp hp).1).mpr hp⟩

end AffineCylinders

section RegionsAndYoungDuality

private lemma extTriCylinder_singleton {m : ℕ} [NeZero m] {N : ℝ} (i j : Fin 2) :
    extTriCylinder m N [i] [j] = extTriBranch m N i ∩ extNablaBranch m N j := by
  rw [extTriCylinder_def]
  exact cyl_singleton (f := extTriMap m) (g := extTriMapInv m)
    (extTriBranch m N) (extNablaBranch m N) (fun _ ↦ extTriBranch_sub.1) i j
private lemma affineTriCylinder_singleton {m : ℕ} [NeZero m] {N : ℝ} (i j : Fin 2) :
    affineTriCylinder m N [i] [j] = affineTriBranch m N i ∩ affineNablaBranch m N j := by
  rw [affineTriCylinder_def]
  exact cyl_singleton (f := affineTriMap m N) (g := affineTriMapInv m N)
    (affineTriBranch m N) (affineNablaBranch m N)
    (fun b ↦ by rcases fin_two_cases b with rfl | rfl <;> exact fun _ h ↦ h.1) i j

/-- Identification of Region I with $\tilde{\triangle}_{(0) \times [1]}$. -/
theorem extTriCylinder_regionI (m : ℕ) [NeZero m] (N : ℝ) :
    extTriCylinder m N [0] [1] = regionI m N := by rw [extTriCylinder_singleton, regionI_def]; simp
/-- Identification of Region II with $\tilde{\triangle}_{(1) \times [1]}$. -/
theorem extTriCylinder_regionII (m : ℕ) [NeZero m] (N : ℝ) :
    extTriCylinder m N [1] [1] = regionII m N := by
  rw [extTriCylinder_singleton, regionII_def]; simp
/-- Identification of Region III with $\tilde{\triangle}_{(1) \times [0]}$. -/
theorem extTriCylinder_regionIII (m : ℕ) [NeZero m] (N : ℝ) :
    extTriCylinder m N [1] [0] = regionIII m N := by
  rw [extTriCylinder_singleton, regionIII_def]; simp
/-- Identification of Region IV with $\tilde{\triangle}_{(0) \times [0]}$. -/
theorem extTriCylinder_regionIV (m : ℕ) [NeZero m] (N : ℝ) :
    extTriCylinder m N [0] [0] = regionIV m N := by
  rw [extTriCylinder_singleton, regionIV_def]; simp

/-- Identification of the affine Region I cylinder $\tilde{\triangle}_{(0) \times [1]}^A$. -/
theorem affineTriCylinder_regionI (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinder m N [0] [1] = affineTriZero m N ∩ affineNablaOne m N := by
  rw [affineTriCylinder_singleton]; simp
/-- Identification of the affine Region II cylinder $\tilde{\triangle}_{(1) \times [1]}^A$. -/
theorem affineTriCylinder_regionII (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinder m N [1] [1] = affineTriOne m N ∩ affineNablaOne m N := by
  rw [affineTriCylinder_singleton]; simp
/-- Identification of the affine Region III cylinder $\tilde{\triangle}_{(1) \times [0]}^A$. -/
theorem affineTriCylinder_regionIII (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinder m N [1] [0] = affineTriOne m N ∩ affineNablaZero m N := by
  rw [affineTriCylinder_singleton]; simp
/-- Identification of the affine Region IV cylinder $\tilde{\triangle}_{(0) \times [0]}^A$. -/
theorem affineTriCylinder_regionIV (m : ℕ) [NeZero m] (N : ℝ) :
    affineTriCylinder m N [0] [0] = affineTriZero m N ∩ affineNablaZero m N := by
  rw [affineTriCylinder_singleton]; simp

/-- Global intertwining on $\tilde{\nabla}_0(N) \cup \tilde{\nabla}_1(N)$:
$\mathcal{Y}(\tilde{T}^{-1}(p)) = \tilde{T}(\mathcal{Y}(p))$. -/
theorem youngConj_extTriMapInv {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extNablaZero m N ∪ extNablaOne m N) :
    youngConj m (extTriMapInv m p) = extTriMap m (youngConj m p) := by
  have hy : youngConj m p ∈ extTriZero m N ∪ extTriOne m N :=
    hp.elim (fun h ↦ Or.inl (youngConj_mem_extTriZero_iff.mpr h))
      (fun h ↦ Or.inr (youngConj_mem_extTriOne_iff.mpr h))
  simpa using (congrArg (youngConj m) (youngConj_extTriMap hy)).symm

/-- Full Young cylinder duality: $\mathcal{Y}(p) \in \tilde{\triangle}_{\mathrm{fwd} \times
\mathrm{bwd}} \iff p \in \tilde{\triangle}_{\mathrm{bwd} \times \mathrm{fwd}}$. -/
theorem youngConj_mem_extTriCylinder_iff {m : ℕ} [NeZero m] {N : ℝ} {fwd bwd : List (Fin 2)}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extTriCylinder m N fwd bwd ↔ p ∈ extTriCylinder m N bwd fwd := by
  have hdir : ∀ {f b : List (Fin 2)} {x : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)},
      x ∈ extTriCylinder m N b f → youngConj m x ∈ extTriCylinder m N f b := fun {f b x} hx ↦ by
    have hx' := mem_extTriCylinder_iff.mp hx
    refine mem_extTriCylinder_iff.mpr ⟨youngConj_mem_partSpace hx'.1, fun r hr ↦ ?_, fun l hl ↦ ?_⟩
    · rw [← iterate_intertwine (fun _ hy ↦ youngConj_extTriMapInv hy)
        (fun j hj ↦ extNablaBranch_sub.2 (hx'.2.2 j (hj.trans hr)))]
      rcases fin_two_cases f[r] with h | h <;> rw [h]
      · rw [extTriBranch_zero]
        exact youngConj_mem_extTriZero_iff.mpr (by simpa [h] using hx'.2.2 r hr)
      · rw [extTriBranch_one]
        exact youngConj_mem_extTriOne_iff.mpr (by simpa [h] using hx'.2.2 r hr)
    · rw [← iterate_intertwine (fun _ hy ↦ youngConj_extTriMap hy)
        (fun j hj ↦ extTriBranch_sub.2 (hx'.2.1 j (hj.trans hl)))]
      rcases fin_two_cases b[l] with h | h <;> rw [h]
      · rw [extNablaBranch_zero]
        exact youngConj_mem_extNablaZero_iff.mpr (by simpa [h] using hx'.2.1 l hl)
      · rw [extNablaBranch_one]
        exact youngConj_mem_extNablaOne_iff.mpr (by simpa [h] using hx'.2.1 l hl)
  exact ⟨fun h ↦ youngConj_youngConj m p ▸ hdir h, hdir⟩
/-- $\mathcal{Y}$ maps $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}}$ bijectively onto
$\tilde{\triangle}_{\mathrm{bwd} \times \mathrm{fwd}}$. -/
theorem bijOn_youngConj_extTriCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List (Fin 2)) :
    Set.BijOn (youngConj m) (extTriCylinder m N fwd bwd) (extTriCylinder m N bwd fwd) :=
  bijOn_invol_iff (P := Set.univ) (Set.subset_univ _) (Set.subset_univ _)
    (fun x _ ↦ youngConj_youngConj m x) (fun _ _ ↦ youngConj_mem_extTriCylinder_iff)
    (fun _ _ ↦ youngConj_mem_extTriCylinder_iff)
/-- Young conjugation preserves membership in `extTriBiDomain m N`. -/
theorem youngConj_mem_extTriBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    youngConj m p ∈ extTriBiDomain m N ↔ p ∈ extTriBiDomain m N := by
  have hdir : ∀ {x : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)},
      x ∈ extTriBiDomain m N → youngConj m x ∈ extTriBiDomain m N := fun hx ↦ by
    have hx' := mem_extTriBiDomain_iff.mp hx
    refine mem_extTriBiDomain_iff.mpr ⟨youngConj_mem_partSpace hx'.1, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [← iterate_intertwine (fun _ hy ↦ youngConj_extTriMapInv hy) (fun j _ ↦ hx'.2.2 j)]
      exact (hx'.2.2 n).elim (fun h ↦ Or.inl (youngConj_mem_extTriZero_iff.mpr h))
        (fun h ↦ Or.inr (youngConj_mem_extTriOne_iff.mpr h))
    · rw [← iterate_intertwine (fun _ hy ↦ youngConj_extTriMap hy) (fun j _ ↦ hx'.2.1 j)]
      exact (hx'.2.1 n).elim (fun h ↦ Or.inl (youngConj_mem_extNablaZero_iff.mpr h))
        (fun h ↦ Or.inr (youngConj_mem_extNablaOne_iff.mpr h))
  exact ⟨fun h ↦ youngConj_youngConj m p ▸ hdir h, hdir⟩
/-- Young conjugation restricts to a self-bijection on `extTriBiDomain m N`. -/
theorem bijOn_youngConj_extTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (youngConj m) (extTriBiDomain m N) (extTriBiDomain m N) :=
  bijOn_invol_iff (P := Set.univ) (Set.subset_univ _) (Set.subset_univ _)
    (fun x _ ↦ youngConj_youngConj m x) (fun _ _ ↦ youngConj_mem_extTriBiDomain_iff)
    (fun _ _ ↦ youngConj_mem_extTriBiDomain_iff)

private lemma affineYoungConj_invol_mem {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N (affineYoungConj m N q) = q :=
  affineYoungConj_involutive (by
    have hsum : 0 ≤ ∑ j : Fin m, q.2 j := Finset.sum_nonneg fun j _ ↦ (hq.2.1 j).le
    linarith [hq.2.2])
/-- Affine Young cylinder duality on $\tilde{\triangle}_m^A(N)$. -/
theorem affineYoungConj_mem_affineTriCylinder_iff {m : ℕ} [NeZero m] {N : ℝ}
    {fwd bwd : List (Fin 2)} {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineTriCylinder m N fwd bwd ↔ q ∈ affineTriCylinder m N bwd fwd := by
  have hs := affineSection_mem_partSpace hq
  rw [affineYoungConj_eq_affineProj_youngConj,
    affineProj_mem_affineTriCylinder_iff (youngConj_mem_partSpace hs),
    youngConj_mem_extTriCylinder_iff, ← affineProj_mem_affineTriCylinder_iff hs,
    affineProj_affineSection]
/-- $\mathcal{Y}_A$ maps $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}}^A$ bijectively onto
$\tilde{\triangle}_{\mathrm{bwd} \times \mathrm{fwd}}^A$. -/
theorem bijOn_affineYoungConj_affineTriCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List (Fin 2)) :
    Set.BijOn (affineYoungConj m N) (affineTriCylinder m N fwd bwd)
      (affineTriCylinder m N bwd fwd) :=
  bijOn_invol_iff (fun _ h ↦ (mem_affineTriCylinder_iff.mp h).1)
    (fun _ h ↦ (mem_affineTriCylinder_iff.mp h).1) (fun _ ↦ affineYoungConj_invol_mem)
    (fun _ ↦ affineYoungConj_mem_affineTriCylinder_iff)
    (fun _ ↦ affineYoungConj_mem_affineTriCylinder_iff)
/-- Affine Young conjugation preserves membership in `affineTriBiDomain m N`. -/
theorem affineYoungConj_mem_affineTriBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affinePartSpace m N) :
    affineYoungConj m N q ∈ affineTriBiDomain m N ↔ q ∈ affineTriBiDomain m N := by
  have hs := affineSection_mem_partSpace hq
  rw [affineYoungConj_eq_affineProj_youngConj,
    affineProj_mem_affineTriBiDomain_iff (youngConj_mem_partSpace hs),
    youngConj_mem_extTriBiDomain_iff, ← affineProj_mem_affineTriBiDomain_iff hs,
    affineProj_affineSection]
/-- Affine Young conjugation restricts to a self-bijection on `affineTriBiDomain m N`. -/
theorem bijOn_affineYoungConj_affineTriBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (affineYoungConj m N) (affineTriBiDomain m N) (affineTriBiDomain m N) :=
  bijOn_invol_iff (fun _ h ↦ (mem_affineTriBiDomain_iff.mp h).1)
    (fun _ h ↦ (mem_affineTriBiDomain_iff.mp h).1) (fun _ ↦ affineYoungConj_invol_mem)
    (fun _ ↦ affineYoungConj_mem_affineTriBiDomain_iff)
    (fun _ ↦ affineYoungConj_mem_affineTriBiDomain_iff)

end RegionsAndYoungDuality

section ShiftFormulaCounterexamples

/-- Counterexample to the printed off-by-one homogeneous cylinder shift formula at $k = 1$. -/
theorem extTriCylinder_shift_sourceFormula_counterexample (m : ℕ) [NeZero m] {N : ℝ}
    (hN : 0 < N) :
    Disjoint (extTriMap m '' extTriCylinder m N [0, 1] [0]) (extTriCylinder m N [] [1, 0, 0]) ∧
      (extTriMap m '' extTriCylinder m N [0, 1] [0]).Nonempty ∧
      extTriMap m '' extTriCylinder m N [0, 1] [0] ≠ extTriCylinder m N [] [1, 0, 0] :=
  shift_counterexample (image_extTriMap_extTriCylinder m N 0 [1] [0])
    (extNablaZero_disjoint_extNablaOne N)
    (fun _ h ↦ by simpa using (mem_extTriCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (fun _ h ↦ by simpa using (mem_extTriCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (nonempty_extTriCylinder m hN [1] [0, 0])
/-- Counterexample to the printed off-by-one affine cylinder shift formula at $k = 1$. -/
theorem affineTriCylinder_shift_sourceFormula_counterexample (m : ℕ) [NeZero m] {N : ℝ}
    (hN : 0 < N) :
    Disjoint (affineTriMap m N '' affineTriCylinder m N [0, 1] [0])
        (affineTriCylinder m N [] [1, 0, 0]) ∧
      (affineTriMap m N '' affineTriCylinder m N [0, 1] [0]).Nonempty ∧
      affineTriMap m N '' affineTriCylinder m N [0, 1] [0] ≠
        affineTriCylinder m N [] [1, 0, 0] :=
  shift_counterexample (image_affineTriMap_affineTriCylinder m N 0 [1] [0])
    (affineNablaZero_disjoint_affineNablaOne N)
    (fun _ h ↦ by simpa using (mem_affineTriCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (fun _ h ↦ by simpa using (mem_affineTriCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (nonempty_affineTriCylinder m hN [1] [0, 0])

end ShiftFormulaCounterexamples

attribute [nolint defsWithUnderscore]
  extTriCylinder affineTriCylinder extTriBranch extNablaBranch extTriBiDomain
  extTriBiDomainEquiv affineTriBranch affineNablaBranch affineTriBiDomain affineTriBiDomainEquiv

end Papers.arxiv_2606_28014
