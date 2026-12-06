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

public import Papers.arxiv_2606_28014.FastAffineMap
public import Papers.arxiv_2606_28014.CylindersAndShift

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Fast Cylinders, Shift Maps, and Bi-Infinite Domains

Formalization of Sections 9.2 and 10.2 of Joe Fox and Thomas Garrity, *The Natural Extension for
the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal Symmetry from Young
Conjugation* (`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, lines 1726–1751 and
1868–1894), proved under standard Lean axioms.

## Main declarations

- **Base fast domains & cylinders**: `fastTriFwdDomain`, `fastTriCylinder`,
  `image_fastTriMap_fastTriCylinder`, `nonempty_fastTriCylinder`, `affineBaseFastFwdDomain`,
  `affineBaseFastCylinder`, `image_affineBaseFastMap_affineBaseFastCylinder`,
  `nonempty_affineBaseFastCylinder`.
- **Homogeneous fast cylinders & bi-infinite domain (Section 9.2)**: `extFastCylinder`,
  `image_extFastMap_extFastCylinder`, `image_extFastMapInv_extFastCylinder`,
  `image_iterate_extFastMap_extFastCylinder`, `image_iterate_extFastMapInv_extFastCylinder`,
  `extFastBiDomain`, `bijOn_extFastMap_biDomain`, `bijOn_extFastMapInv_biDomain`,
  `extFastBiDomainEquiv`, `fst_mem_fastTriFwdDomain_of_mem_extFastBiDomain`,
  `surjOn_fst_extFastBiDomain`, `preimage_fst_fastTriCylinder_inter_extFastBiDomain`,
  `nonempty_extFastBiDomain`, `nonempty_extFastCylinder`.
- **Affine fast cylinders & bi-infinite domain (Section 10.2)**: `affineFastCylinder`,
  `affineProj_mem_affineFastCylinder_iff`, `image_affineProj_extFastCylinder`,
  `image_affineFastMap_affineFastCylinder`, `image_affineFastMapInv_affineFastCylinder`,
  `image_iterate_affineFastMap_affineFastCylinder`,
  `image_iterate_affineFastMapInv_affineFastCylinder`, `affineFastBiDomain`,
  `affineProj_mem_affineFastBiDomain_iff`, `image_affineProj_extFastBiDomain`,
  `bijOn_affineFastMap_biDomain`, `bijOn_affineFastMapInv_biDomain`, `affineFastBiDomainEquiv`,
  `fst_mem_affineBaseFastFwdDomain_of_mem_affineFastBiDomain`, `surjOn_fst_affineFastBiDomain`,
  `preimage_fst_affineBaseFastCylinder_inter_affineFastBiDomain`, `nonempty_affineFastBiDomain`,
  `nonempty_affineFastCylinder`.
- **Source-formula counterexamples**: `extFastCylinder_shift_sourceFormula_counterexample`,
  `affineFastCylinder_shift_sourceFormula_counterexample`.

## Formalization notes

- `Garrity-Fox_Tree_Structure.tex`, lines 1735 and 1877: the backward cylinder condition prints
  $i_l$ instead of $j_l$, and lines 1741 and 1883 print the off-by-one shift
  $(i_{k+1}, \ldots, i_{n_1}) \times (i_k, i_{k-1}, \ldots, i_{k_0}, j_0, \ldots, j_{n_2})$
  instead of $(i_k, \ldots, i_{n_1}) \times (i_{k-1}, \ldots, i_0, j_0, \ldots, j_{n_2})$.
  The repaired shift laws are proved in `image_iterate_extFastMap_extFastCylinder` and
  `image_iterate_affineFastMap_affineFastCylinder`, with counterexamples at $k = 1$ in
  `extFastCylinder_shift_sourceFormula_counterexample` and
  `affineFastCylinder_shift_sourceFormula_counterexample`.
-/

public section

namespace Papers.arxiv_2606_28014

open scoped BigOperators

section Helpers

private lemma bijOn_of_inv {α : Type*} {f g : α → α} {A B : Set α}
    (hf : ∀ x ∈ A, f x ∈ B) (hg : ∀ y ∈ B, g y ∈ A)
    (hgf : ∀ x ∈ A, g (f x) = x) (hfg : ∀ y ∈ B, f (g y) = y) : Set.BijOn f A B :=
  ⟨hf, fun x hx y hy h ↦ by rw [← hgf x hx, ← hgf y hy, h], fun y hy ↦ ⟨g y, hg y hy, hfg y hy⟩⟩

private lemma image_inv_of_image {α : Type*} {f g : α → α} {A B : Set α}
    (h : f '' A = B) (hgf : ∀ x ∈ A, g (f x) = x) : g '' B = A := by
  rw [← h, ← Set.image_comp]; exact (Set.image_congr hgf).trans (by simp)

private lemma iterate_intertwine {α β : Type*} {π : α → β} {f : α → α} {g : β → β} {U : Set α}
    (h : ∀ y ∈ U, π (f y) = g (π y)) {x : α} {r : ℕ} (hx : ∀ j < r, f^[j] x ∈ U) :
    π (f^[r] x) = g^[r] (π x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        h _ (hx r (Nat.lt_succ_self r)), ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)]

private lemma cyl_mem_shift {α ι : Type*} {f g : α → α} {P : Set α} {F B : ι → Set α}
    {a : ι} {fwd bwd : List ι} {x : α} (hmaps : ∀ b, ∀ y ∈ F b, f y ∈ B b)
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

private lemma cyl_image_shift {α ι : Type*} {f g : α → α} {P : Set α} {F B : ι → Set α}
    (hmaps : ∀ b, ∀ y ∈ F b, f y ∈ B b) (hmaps' : ∀ b, ∀ y ∈ B b, g y ∈ F b)
    (hFsub : ∀ b, F b ⊆ P) (hBsub : ∀ b, B b ⊆ P)
    (hgf : ∀ b, ∀ x ∈ F b, g (f x) = x) (hfg : ∀ b, ∀ y ∈ B b, f (g y) = y)
    (a : ι) (fwd bwd : List ι) :
    f '' {x ∈ P | (∀ r (hr : r < (a :: fwd).length), f^[r] x ∈ F (a :: fwd)[r]) ∧
        (∀ l (hl : l < bwd.length), g^[l] x ∈ B bwd[l])} =
      {y ∈ P | (∀ r (hr : r < fwd.length), f^[r] y ∈ F fwd[r]) ∧
        (∀ l (hl : l < (a :: bwd).length), g^[l] y ∈ B (a :: bwd)[l])} := by
  ext y; refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ cyl_mem_shift hmaps hBsub hgf hx, fun hy ↦ ?_⟩
  have h := cyl_mem_shift hmaps' hFsub hfg ⟨hy.1, hy.2.2, hy.2.1⟩
  exact ⟨g y, ⟨h.1, h.2.2, h.2.1⟩, hfg a y (by simpa using hy.2.2 0 (Nat.zero_lt_succ _))⟩

private lemma cyl_image_iterate {α ι : Type*} {f : α → α} {C : List ι → List ι → Set α}
    (hstep : ∀ a fwd bwd, f '' C (a :: fwd) bwd = C fwd (a :: bwd))
    (fwd bwd : List ι) {k : ℕ} (hk : k ≤ fwd.length) :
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

private lemma shift_counterexample {α : Type*} {f : α → α} {C : List ℕ → List ℕ → Set α}
    {A B : Set α} (hstep : f '' C [0, 1] [0] = C [1] [0, 0]) (hdisj : Disjoint A B)
    (hA : ∀ x ∈ C [1] [0, 0], x ∈ A) (hB : ∀ x ∈ C [] [1, 0, 0], x ∈ B)
    (hne : (C [1] [0, 0]).Nonempty) :
    Disjoint (f '' C [0, 1] [0]) (C [] [1, 0, 0]) ∧ (f '' C [0, 1] [0]).Nonempty ∧
      f '' C [0, 1] [0] ≠ C [] [1, 0, 0] := by
  rw [hstep]
  have hd : Disjoint (C [1] [0, 0]) (C [] [1, 0, 0]) :=
    Set.disjoint_left.mpr fun x hx0 hx1 ↦ Set.disjoint_left.mp hdisj (hA x hx0) (hB x hx1)
  exact ⟨hd, hne, fun heq ↦ let ⟨_, hx⟩ := hne; Set.disjoint_left.mp hd hx (heq ▸ hx)⟩

private lemma fast_root_exists (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ (m + 1) + r = 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ (m + 1) + x - 1
  obtain ⟨r, ⟨hr0, hr1⟩, hreq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (by fun_prop : ContinuousOn f (Set.Icc 0 1)) (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by simp [f])
  exact ⟨r, lt_of_le_of_ne hr0 fun h ↦ by simp [f, ← h] at hreq,
    lt_of_le_of_ne hr1 fun h ↦ by simp [f, h] at hreq, sub_eq_zero.mp hreq⟩

end Helpers

section BaseFastCylinders

/-- Forward orbit domain of the homogeneous base fast map $G$ on $\triangle(m)$. -/
def fastTriFwdDomain (m : ℕ) [NeZero m] : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m | ∀ r : ℕ, (fastTriMap m)^[r] lam ∈ ⋃ n, fastTriDomain m n}
theorem fastTriFwdDomain_def (m : ℕ) [NeZero m] :
    fastTriFwdDomain m =
      {lam ∈ triCone m | ∀ r : ℕ, (fastTriMap m)^[r] lam ∈ ⋃ n, fastTriDomain m n} := (rfl)
@[simp, grind =] theorem mem_fastTriFwdDomain_iff {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ} :
    lam ∈ fastTriFwdDomain m ↔
      lam ∈ triCone m ∧ ∀ r : ℕ, (fastTriMap m)^[r] lam ∈ ⋃ n, fastTriDomain m n := by
  rw [fastTriFwdDomain_def]; rfl

/-- Homogeneous base fast cylinder $\triangle_{\mathrm{fwd}}^G \subset \triangle(m)$. -/
def fastTriCylinder (m : ℕ) [NeZero m] (fwd : List ℕ) : Set (Fin (m + 1) → ℝ) :=
  {lam ∈ triCone m |
    ∀ (r : ℕ) (hr : r < fwd.length), (fastTriMap m)^[r] lam ∈ fastTriDomain m fwd[r]}
theorem fastTriCylinder_def (m : ℕ) [NeZero m] (fwd : List ℕ) :
    fastTriCylinder m fwd = {lam ∈ triCone m |
      ∀ (r : ℕ) (hr : r < fwd.length), (fastTriMap m)^[r] lam ∈ fastTriDomain m fwd[r]} := (rfl)
@[simp, grind =] theorem mem_fastTriCylinder_iff {m : ℕ} [NeZero m] {fwd : List ℕ}
    {lam : Fin (m + 1) → ℝ} :
    lam ∈ fastTriCylinder m fwd ↔ lam ∈ triCone m ∧
      ∀ (r : ℕ) (hr : r < fwd.length), (fastTriMap m)^[r] lam ∈ fastTriDomain m fwd[r] := by
  rw [fastTriCylinder_def]; rfl
@[simp] theorem fastTriCylinder_nil (m : ℕ) [NeZero m] : fastTriCylinder m [] = triCone m := by
  ext lam; simp

private lemma fastTriStep_surjOn (m : ℕ) [NeZero m] (a : ℕ) :
    Set.SurjOn (fastTriStep m a) (fastTriDomain m a) (triCone m) := by
  intro mu hmu
  let lam : Fin (m + 1) → ℝ := (extFastStepInv m a (mu, fun _ ↦ 0)).1
  have hcone : lam ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    refine ⟨fun i ↦ ?_, by dsimp [lam]; rw [← Fin.succ_affineIdxLast, extFastStepInv_fst_succ]
                           exact triCone_pos hmu _⟩
    dsimp [lam]; rw [extFastStepInv_fst_succ]
    by_cases hi : i = 0
    · subst hi; rw [Fin.castSucc_zero', extFastStepInv_fst_zero]
      have := mul_nonneg (Nat.cast_nonneg a) (triCone_pos hmu (affineIdxLast m).castSucc).le
      linarith [hmu.2]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      let k : Fin m := ⟨i.val - 1, by omega⟩
      have hcast : i.castSucc = k.succ := Fin.ext (by simp [k]; omega)
      rw [hcast, extFastStepInv_fst_succ]; exact hmu.1 (Fin.lt_def.mpr (by dsimp [k]; omega))
  have h1 : lam (idx1 m) = mu 0 := by
    dsimp [lam]; rw [idx1_eq_succ_zero, extFastStepInv_fst_succ, Fin.castSucc_zero']
  have hl : lam (Fin.last m) = mu (affineIdxLast m).castSucc := by
    dsimp [lam]; rw [← Fin.succ_affineIdxLast, extFastStepInv_fst_succ]
  refine ⟨lam, mem_fastTriDomain_iff.mpr ⟨hcone, ?_, ?_⟩, ?_⟩
  · dsimp [lam] at h1 hl ⊢; rw [extFastStepInv_fst_zero, h1, hl]; linarith [hmu.2]
  · dsimp [lam] at h1 hl ⊢; rw [extFastStepInv_fst_zero, h1, hl]
    linarith [hmu.1 (Fin.castSucc_lt_last (affineIdxLast m))]
  · have h := congrArg Prod.fst (extFastStep_extFastStepInv m a (mu, fun _ ↦ 0))
    rw [extFastStep_fst] at h; exact h

/-- One-step image formula for homogeneous base fast cylinders under $G$. -/
theorem image_fastTriMap_fastTriCylinder (m : ℕ) [NeZero m] (a : ℕ) (fwd : List ℕ) :
    fastTriMap m '' fastTriCylinder m (a :: fwd) = fastTriCylinder m fwd := by
  ext mu; constructor
  · rintro ⟨lam, hlam, rfl⟩
    have hlam' := mem_fastTriCylinder_iff.mp hlam
    have ha : lam ∈ fastTriDomain m a := by simpa using hlam'.2 0 (Nat.zero_lt_succ _)
    refine mem_fastTriCylinder_iff.mpr ⟨fastTriMap_eq_fastTriStep_of_mem ha ▸
      fastTriStep_mem_triCone ha, fun r hr ↦ ?_⟩
    rw [← Function.iterate_succ_apply]; exact hlam'.2 (r + 1) (Nat.succ_lt_succ hr)
  · intro hmu; have hmu' := mem_fastTriCylinder_iff.mp hmu
    obtain ⟨lam, hlam, hstep⟩ := fastTriStep_surjOn m a hmu'.1
    have hmap : fastTriMap m lam = mu := (fastTriMap_eq_fastTriStep_of_mem hlam).trans hstep
    refine ⟨lam, mem_fastTriCylinder_iff.mpr
      ⟨(mem_fastTriDomain_iff.mp hlam).1, fun r hr ↦ ?_⟩, hmap⟩
    cases r with
    | zero => simpa using hlam
    | succ r => rw [Function.iterate_succ_apply, hmap]; exact hmu'.2 r (Nat.lt_of_succ_lt_succ hr)

/-- Non-vacuity: every homogeneous base fast cylinder `fastTriCylinder m fwd` is nonempty. -/
theorem nonempty_fastTriCylinder (m : ℕ) [NeZero m] (fwd : List ℕ) :
    (fastTriCylinder m fwd).Nonempty := by
  induction fwd with
  | nil =>
      obtain ⟨p, hp⟩ := nonempty_extFastDom m zero_lt_one 0
      exact ⟨p.1, by simpa using (mem_fastTriDomain_iff.mp (mem_extFastDom_iff.mp hp).2).1⟩
  | cons a rest ih =>
      obtain ⟨mu, hmu⟩ := ih
      obtain ⟨lam, hlam, _⟩ := (image_fastTriMap_fastTriCylinder m a rest).symm ▸ hmu
      exact ⟨lam, hlam⟩

/-- Forward orbit domain of the affine base fast map $G^A$ on $\triangle_m^A$. -/
def affineBaseFastFwdDomain (m : ℕ) [NeZero m] : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | ∀ r : ℕ, (affineBaseFastMap m)^[r] t ∈ ⋃ n, affineBaseFastDomain m n}
theorem affineBaseFastFwdDomain_def (m : ℕ) [NeZero m] :
    affineBaseFastFwdDomain m = {t ∈ affineSimplex m |
      ∀ r : ℕ, (affineBaseFastMap m)^[r] t ∈ ⋃ n, affineBaseFastDomain m n} := (rfl)
@[simp, grind =] theorem mem_affineBaseFastFwdDomain_iff {m : ℕ} [NeZero m] {t : Fin m → ℝ} :
    t ∈ affineBaseFastFwdDomain m ↔ t ∈ affineSimplex m ∧
      ∀ r : ℕ, (affineBaseFastMap m)^[r] t ∈ ⋃ n, affineBaseFastDomain m n := by
  rw [affineBaseFastFwdDomain_def]; rfl

/-- Affine base fast cylinder $\triangle_{\mathrm{fwd}}^{G,A} \subset \triangle_m^A$. -/
def affineBaseFastCylinder (m : ℕ) [NeZero m] (fwd : List ℕ) : Set (Fin m → ℝ) :=
  {t ∈ affineSimplex m | ∀ (r : ℕ) (hr : r < fwd.length),
    (affineBaseFastMap m)^[r] t ∈ affineBaseFastDomain m fwd[r]}
theorem affineBaseFastCylinder_def (m : ℕ) [NeZero m] (fwd : List ℕ) :
    affineBaseFastCylinder m fwd = {t ∈ affineSimplex m | ∀ (r : ℕ) (hr : r < fwd.length),
      (affineBaseFastMap m)^[r] t ∈ affineBaseFastDomain m fwd[r]} := (rfl)
@[simp, grind =] theorem mem_affineBaseFastCylinder_iff {m : ℕ} [NeZero m] {fwd : List ℕ}
    {t : Fin m → ℝ} :
    t ∈ affineBaseFastCylinder m fwd ↔ t ∈ affineSimplex m ∧
      ∀ (r : ℕ) (hr : r < fwd.length),
        (affineBaseFastMap m)^[r] t ∈ affineBaseFastDomain m fwd[r] := by
  rw [affineBaseFastCylinder_def]; rfl
@[simp] theorem affineBaseFastCylinder_nil (m : ℕ) [NeZero m] :
    affineBaseFastCylinder m [] = affineSimplex m := by ext t; simp

private noncomputable def baseProj (m : ℕ) (lam : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i ↦ lam i.succ / lam 0

private lemma baseProj_cons_one {m : ℕ} (t : Fin m → ℝ) : baseProj m (Fin.cons 1 t) = t := by
  ext i; simp [baseProj]

private lemma cons_one_baseProj {m : ℕ} {lam : Fin (m + 1) → ℝ} (h0 : lam 0 ≠ 0) :
    Fin.cons (1 : ℝ) (baseProj m lam) = (lam 0)⁻¹ • lam := by
  ext i; refine Fin.cases (by simp [h0]) (fun j ↦ ?_) i
  simp [baseProj, inv_mul_eq_div]

private lemma baseProj_mem_affineSimplex {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (hlam : lam ∈ triCone m) : baseProj m lam ∈ affineSimplex m := by
  have h0 : 0 < lam 0 := triCone_pos hlam 0
  rw [← cons_one_mem_triCone_iff, cons_one_baseProj h0.ne']
  exact smul_mem_triCone (inv_pos.mpr h0) hlam

private lemma baseProj_mem_affineBaseFastDomain_iff {m : ℕ} [NeZero m] {n : ℕ}
    {lam : Fin (m + 1) → ℝ} (hlam : lam ∈ triCone m) :
    baseProj m lam ∈ affineBaseFastDomain m n ↔ lam ∈ fastTriDomain m n := by
  have h0 : 0 < lam 0 := triCone_pos hlam 0
  rw [mem_affineBaseFastDomain_iff, mem_fastTriDomain_iff]
  simp only [baseProj_mem_affineSimplex hlam, hlam, true_and, baseProj, ← idx1_eq_succ_zero,
    Fin.succ_affineIdxLast]
  have h1 : (1 : ℝ) - lam (idx1 m) / lam 0 - (n : ℝ) * (lam (Fin.last m) / lam 0) =
      (lam 0 - lam (idx1 m) - (n : ℝ) * lam (Fin.last m)) / lam 0 := by field_simp
  have h2 : (1 : ℝ) - lam (idx1 m) / lam 0 - ((n : ℝ) + 1) * (lam (Fin.last m) / lam 0) =
      (lam 0 - lam (idx1 m) - ((n : ℝ) + 1) * lam (Fin.last m)) / lam 0 := by field_simp
  rw [h1, h2, lt_div_iff₀ h0, div_lt_iff₀ h0, zero_mul]

private lemma baseProj_fastTriMap {m : ℕ} [NeZero m] {lam : Fin (m + 1) → ℝ}
    (hlam : lam ∈ triCone m) :
    baseProj m (fastTriMap m lam) = affineBaseFastMap m (baseProj m lam) := by
  have h0 : 0 < lam 0 := triCone_pos hlam 0
  have h1 : 0 < lam (idx1 m) := triCone_pos hlam (idx1 m)
  have hidx : fastTriIndex m lam = affineBaseFastIndex m (baseProj m lam) := by
    rw [fastTriIndex_def, affineBaseFastIndex_def]
    simp only [baseProj, ← idx1_eq_succ_zero, ← Fin.succ_affineIdxLast]; congr 1; field_simp
  ext i; rw [fastTriMap_def, affineBaseFastMap_def, ← hidx]
  simp only [baseProj, fastTriStep_zero, affineBaseFastStep_apply, ← idx1_eq_succ_zero,
    Fin.succ_affineIdxLast]
  split_ifs with hi
  · rw [show i.succ = (⟨i.val + 1, hi⟩ : Fin m).castSucc from rfl, fastTriStep_castSucc]
    field_simp
  · have hl : i = affineIdxLast m := Fin.ext (by simp; have := i.isLt; omega)
    rw [hl, Fin.succ_affineIdxLast, fastTriStep_last]; field_simp

private lemma baseProj_mem_affineBaseFastCylinder_iff {m : ℕ} [NeZero m] {fwd : List ℕ}
    {lam : Fin (m + 1) → ℝ} (hlam : lam ∈ triCone m) :
    baseProj m lam ∈ affineBaseFastCylinder m fwd ↔ lam ∈ fastTriCylinder m fwd := by
  rw [mem_affineBaseFastCylinder_iff, mem_fastTriCylinder_iff]
  simp only [baseProj_mem_affineSimplex hlam, hlam, true_and]
  exact proj_iterate_pullback (π := baseProj m) (f := fastTriMap m) (g := affineBaseFastMap m)
    (P := triCone m) (L := fwd.length) (U := fun k hk ↦ fastTriDomain m fwd[k])
    (V := fun k hk ↦ affineBaseFastDomain m fwd[k]) (fun _ h ↦ baseProj_fastTriMap h)
    (fun _ _ _ h ↦ baseProj_mem_affineBaseFastDomain_iff h)
    (fun _ _ _ h ↦ fastTriMap_eq_fastTriStep_of_mem h ▸ fastTriStep_mem_triCone h) hlam

private lemma baseProj_mem_affineBaseFastFwdDomain_iff {m : ℕ} [NeZero m]
    {lam : Fin (m + 1) → ℝ} (hlam : lam ∈ triCone m) :
    baseProj m lam ∈ affineBaseFastFwdDomain m ↔ lam ∈ fastTriFwdDomain m := by
  rw [mem_affineBaseFastFwdDomain_iff, mem_fastTriFwdDomain_iff]
  simp only [baseProj_mem_affineSimplex hlam, hlam, true_and]
  exact proj_iterate_pullback_all (fun _ h ↦ baseProj_fastTriMap h)
    (fun _ h ↦ by simp only [Set.mem_iUnion, baseProj_mem_affineBaseFastDomain_iff h])
    (fun _ h ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp h
      fastTriMap_eq_fastTriStep_of_mem hn ▸ fastTriStep_mem_triCone hn) hlam

/-- One-step image formula for affine base fast cylinders under $G^A$. -/
theorem image_affineBaseFastMap_affineBaseFastCylinder (m : ℕ) [NeZero m] (a : ℕ) (fwd : List ℕ) :
    affineBaseFastMap m '' affineBaseFastCylinder m (a :: fwd) = affineBaseFastCylinder m fwd := by
  have himg : ∀ u : List ℕ, baseProj m '' fastTriCylinder m u = affineBaseFastCylinder m u :=
    fun u ↦ image_proj_eq (fun _ h ↦ (mem_fastTriCylinder_iff.mp h).1)
      (fun _ h ↦ (mem_affineBaseFastCylinder_iff.mp h).1)
      (fun _ h ↦ cons_one_mem_triCone_iff.mpr h) baseProj_cons_one
      (fun _ h ↦ baseProj_mem_affineBaseFastCylinder_iff h)
  exact image_conj_proj (himg (a :: fwd)) (himg fwd) (fun _ h ↦ (mem_fastTriCylinder_iff.mp h).1)
    (fun _ h ↦ baseProj_fastTriMap h) (image_fastTriMap_fastTriCylinder m a fwd)

/-- Non-vacuity: every affine base fast cylinder `affineBaseFastCylinder m fwd` is nonempty. -/
theorem nonempty_affineBaseFastCylinder (m : ℕ) [NeZero m] (fwd : List ℕ) :
    (affineBaseFastCylinder m fwd).Nonempty := by
  obtain ⟨lam, hlam⟩ := nonempty_fastTriCylinder m fwd
  exact ⟨baseProj m lam,
    (baseProj_mem_affineBaseFastCylinder_iff (mem_fastTriCylinder_iff.mp hlam).1).mpr hlam⟩

end BaseFastCylinders

section HomogeneousFastCylinders

/-- Homogeneous fast cylinder $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}}^G \subset
\tilde{\nabla}_0(N)$. -/
def extFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List ℕ) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ extNablaZero m N |
    (∀ (r : ℕ) (hr : r < fwd.length), (extFastMap m)^[r] p ∈ extFastDom m N fwd[r]) ∧
    (∀ (l : ℕ) (hl : l < bwd.length), (extFastMapInv m)^[l] p ∈ extFastImg m N bwd[l])}
theorem extFastCylinder_def (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List ℕ) :
    extFastCylinder m N fwd bwd = {p ∈ extNablaZero m N |
      (∀ (r : ℕ) (hr : r < fwd.length), (extFastMap m)^[r] p ∈ extFastDom m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length), (extFastMapInv m)^[l] p ∈ extFastImg m N bwd[l])} := (rfl)
@[simp, grind =] theorem mem_extFastCylinder_iff {m : ℕ} [NeZero m] {N : ℝ}
    {fwd bwd : List ℕ} {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extFastCylinder m N fwd bwd ↔ p ∈ extNablaZero m N ∧
      (∀ (r : ℕ) (hr : r < fwd.length), (extFastMap m)^[r] p ∈ extFastDom m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length), (extFastMapInv m)^[l] p ∈ extFastImg m N bwd[l]) := by
  rw [extFastCylinder_def]; rfl
@[simp] theorem extFastCylinder_nil_nil (m : ℕ) [NeZero m] (N : ℝ) :
    extFastCylinder m N [] [] = extNablaZero m N := by ext p; simp

private lemma extFastMap_mapsTo_branch {m : ℕ} [NeZero m] {N : ℝ} (n : ℕ) :
    (∀ p ∈ extFastDom m N n, extFastMap m p ∈ extFastImg m N n) ∧
      (∀ q ∈ extFastImg m N n, extFastMapInv m q ∈ extFastDom m N n) :=
  ⟨fun _ h ↦ extFastMap_eq_extFastStep_of_mem h ▸ extFastStep_mem_extFastImg h,
   fun _ h ↦ extFastMapInv_eq_extFastStepInv_of_mem h ▸ extFastStepInv_mem_extFastDom h⟩

/-- One-step image formula for homogeneous fast cylinders under $\tilde{G}$. -/
theorem image_extFastMap_extFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : ℕ)
    (fwd bwd : List ℕ) :
    extFastMap m '' extFastCylinder m N (a :: fwd) bwd = extFastCylinder m N fwd (a :: bwd) := by
  rw [extFastCylinder_def, extFastCylinder_def]
  exact cyl_image_shift (fun n ↦ (extFastMap_mapsTo_branch n).1)
    (fun n ↦ (extFastMap_mapsTo_branch n).2) (fun _ _ h ↦ (mem_extFastDom_iff.mp h).1)
    (extFastImg_subset_extNablaZero m N)
    (fun n _ h ↦ extFastMapInv_extFastMap (Set.mem_iUnion.mpr ⟨n, h⟩))
    (fun n _ h ↦ extFastMap_extFastMapInv (Set.mem_iUnion.mpr ⟨n, h⟩)) a fwd bwd

/-- One-step image formula for homogeneous fast cylinders under $\tilde{G}^{-1}$. -/
theorem image_extFastMapInv_extFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : ℕ)
    (fwd bwd : List ℕ) :
    extFastMapInv m '' extFastCylinder m N fwd (a :: bwd) = extFastCylinder m N (a :: fwd) bwd :=
  image_inv_of_image (image_extFastMap_extFastCylinder m N a fwd bwd) fun _ hp ↦
    extFastMapInv_extFastMap
      (Set.mem_iUnion.mpr ⟨a, (mem_extFastCylinder_iff.mp hp).2.1 0 (by simp)⟩)

/-- Multi-step homogeneous fast cylinder shift formula for $\tilde{G}^k$
($k \le \mathrm{fwd.length}$). -/
theorem image_iterate_extFastMap_extFastCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List ℕ) {k : ℕ} (hk : k ≤ fwd.length) :
    (extFastMap m)^[k] '' extFastCylinder m N fwd bwd =
      extFastCylinder m N (fwd.drop k) ((fwd.take k).reverse ++ bwd) :=
  cyl_image_iterate (image_extFastMap_extFastCylinder m N) fwd bwd hk

/-- Multi-step inverse homogeneous fast cylinder shift for $(\tilde{G}^{-1})^k$
($k \le \mathrm{bwd.length}$). -/
theorem image_iterate_extFastMapInv_extFastCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List ℕ) {k : ℕ} (hk : k ≤ bwd.length) :
    (extFastMapInv m)^[k] '' extFastCylinder m N fwd bwd =
      extFastCylinder m N ((bwd.take k).reverse ++ fwd) (bwd.drop k) :=
  cyl_image_iterate (C := fun b f ↦ extFastCylinder m N f b)
    (fun a b f ↦ image_extFastMapInv_extFastCylinder m N a f b) bwd fwd hk

/-- The bi-infinite orbit domain of $\tilde{G}$ in $\tilde{\nabla}_0(N)$. -/
def extFastBiDomain (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p ∈ extNablaZero m N |
    (∀ r : ℕ, (extFastMap m)^[r] p ∈ ⋃ n, extFastDom m N n) ∧
    (∀ l : ℕ, (extFastMapInv m)^[l] p ∈ ⋃ n, extFastImg m N n)}
theorem extFastBiDomain_def (m : ℕ) [NeZero m] (N : ℝ) :
    extFastBiDomain m N = {p ∈ extNablaZero m N |
      (∀ r : ℕ, (extFastMap m)^[r] p ∈ ⋃ n, extFastDom m N n) ∧
      (∀ l : ℕ, (extFastMapInv m)^[l] p ∈ ⋃ n, extFastImg m N n)} := (rfl)
@[simp, grind =] theorem mem_extFastBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} :
    p ∈ extFastBiDomain m N ↔ p ∈ extNablaZero m N ∧
      (∀ r : ℕ, (extFastMap m)^[r] p ∈ ⋃ n, extFastDom m N n) ∧
      (∀ l : ℕ, (extFastMapInv m)^[l] p ∈ ⋃ n, extFastImg m N n) := by
  rw [extFastBiDomain_def]; rfl

/-- `extFastMap m` preserves `extFastBiDomain m N`. -/
theorem extFastMap_mem_extFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extFastBiDomain m N) :
    extFastMap m p ∈ extFastBiDomain m N :=
  mem_extFastBiDomain_iff.mpr <| biDom_mem_shift (bijOn_extFastMap m N).mapsTo
    (fun _ h ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp h; extFastImg_subset_extNablaZero m N n hn)
    (fun _ ↦ extFastMapInv_extFastMap) (mem_extFastBiDomain_iff.mp hp)

/-- `extFastMapInv m` preserves `extFastBiDomain m N`. -/
theorem extFastMapInv_mem_extFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hq : q ∈ extFastBiDomain m N) :
    extFastMapInv m q ∈ extFastBiDomain m N := by
  have hq' := mem_extFastBiDomain_iff.mp hq
  have h := biDom_mem_shift
    (fun _ hq ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hq
      Set.mem_iUnion.mpr ⟨n, (extFastMap_mapsTo_branch n).2 _ hn⟩)
    (fun _ h ↦ let ⟨_, hn⟩ := Set.mem_iUnion.mp h; (mem_extFastDom_iff.mp hn).1)
    (fun _ ↦ extFastMap_extFastMapInv) ⟨hq'.1, hq'.2.2, hq'.2.1⟩
  exact mem_extFastBiDomain_iff.mpr ⟨h.1, h.2.2, h.2.1⟩

/-- $\tilde{G}$ restricts to a bijection on `extFastBiDomain m N`. -/
theorem bijOn_extFastMap_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (extFastMap m) (extFastBiDomain m N) (extFastBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ extFastMap_mem_extFastBiDomain) (fun _ ↦ extFastMapInv_mem_extFastBiDomain)
    (fun _ h ↦ extFastMapInv_extFastMap ((mem_extFastBiDomain_iff.mp h).2.1 0))
    (fun _ h ↦ extFastMap_extFastMapInv ((mem_extFastBiDomain_iff.mp h).2.2 0))

/-- $\tilde{G}^{-1}$ restricts to a bijection on `extFastBiDomain m N`. -/
theorem bijOn_extFastMapInv_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (extFastMapInv m) (extFastBiDomain m N) (extFastBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ extFastMapInv_mem_extFastBiDomain) (fun _ ↦ extFastMap_mem_extFastBiDomain)
    (fun _ h ↦ extFastMap_extFastMapInv ((mem_extFastBiDomain_iff.mp h).2.2 0))
    (fun _ h ↦ extFastMapInv_extFastMap ((mem_extFastBiDomain_iff.mp h).2.1 0))

/-- The restriction of $\tilde{G}$ to `extFastBiDomain m N` as a self-equivalence. -/
noncomputable def extFastBiDomainEquiv (m : ℕ) [NeZero m] (N : ℝ) :
    extFastBiDomain m N ≃ extFastBiDomain m N where
  toFun p := ⟨extFastMap m p.1, extFastMap_mem_extFastBiDomain p.2⟩
  invFun q := ⟨extFastMapInv m q.1, extFastMapInv_mem_extFastBiDomain q.2⟩
  left_inv p := Subtype.ext (extFastMapInv_extFastMap ((mem_extFastBiDomain_iff.mp p.2).2.1 0))
  right_inv q := Subtype.ext (extFastMap_extFastMapInv ((mem_extFastBiDomain_iff.mp q.2).2.2 0))
@[simp, grind =] theorem extFastBiDomainEquiv_apply (m : ℕ) [NeZero m] (N : ℝ)
    (p : extFastBiDomain m N) :
    (extFastBiDomainEquiv m N p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) = extFastMap m p.1 := (rfl)
@[simp, grind =] theorem extFastBiDomainEquiv_symm_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : extFastBiDomain m N) :
    ((extFastBiDomainEquiv m N).symm q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) =
      extFastMapInv m q.1 := (rfl)

/-- Preimage of a homogeneous fast cylinder with nonempty backward word on
`extFastBiDomain m N`. -/
theorem preimage_extFastMap_extFastCylinder_cons_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : ℕ) (fwd bwd : List ℕ) :
    extFastBiDomain m N ∩ extFastMap m ⁻¹' extFastCylinder m N fwd (a :: bwd) =
      extFastBiDomain m N ∩ extFastCylinder m N (a :: fwd) bwd :=
  cyl_preimage_cons (image_extFastMap_extFastCylinder m N a fwd bwd)
    (image_extFastMapInv_extFastCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_extFastBiDomain_iff.mp hbi).2.1 0) (fun _ ↦ extFastMapInv_extFastMap)

/-- Preimage of a homogeneous fast cylinder with nonempty forward word under $\tilde{G}^{-1}$ on
`extFastBiDomain m N`. -/
theorem preimage_extFastMapInv_extFastCylinder_cons_fwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : ℕ) (fwd bwd : List ℕ) :
    extFastBiDomain m N ∩ extFastMapInv m ⁻¹' extFastCylinder m N (a :: fwd) bwd =
      extFastBiDomain m N ∩ extFastCylinder m N fwd (a :: bwd) :=
  cyl_preimage_cons (image_extFastMapInv_extFastCylinder m N a fwd bwd)
    (image_extFastMap_extFastCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_extFastBiDomain_iff.mp hbi).2.2 0) (fun _ ↦ extFastMap_extFastMapInv)

private lemma fst_iterate_extFastMap {m : ℕ} [NeZero m] (r : ℕ)
    (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    ((extFastMap m)^[r] p).1 = (fastTriMap m)^[r] p.1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fst_extFastMap, ih]

private lemma mem_extFastCylinder_nil_iff {m : ℕ} [NeZero m] {N : ℝ} {fwd : List ℕ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extNablaZero m N) :
    p ∈ extFastCylinder m N fwd [] ↔ p.1 ∈ fastTriCylinder m fwd := by
  rw [mem_extFastCylinder_iff, mem_fastTriCylinder_iff]
  refine ⟨fun ⟨_, hf, _⟩ ↦ ⟨hp.1.1, fun r hr ↦
      fst_iterate_extFastMap r p ▸ (mem_extFastDom_iff.mp (hf r hr)).2⟩,
    fun ⟨_, hf⟩ ↦ ⟨hp, fun r hr ↦ ?_, fun _ hl ↦ (Nat.not_lt_zero _ hl).elim⟩⟩
  induction r with
  | zero => exact mem_extFastDom_iff.mpr ⟨hp, by simpa using hf 0 hr⟩
  | succ r ih =>
      have hr' := ih (Nat.lt_of_succ_lt hr)
      rw [Function.iterate_succ_apply']
      exact mem_extFastDom_iff.mpr
        ⟨extFastImg_subset_extNablaZero m N fwd[r] ((extFastMap_mapsTo_branch _).1 _ hr'),
        by
          rw [fst_extFastMap, fst_iterate_extFastMap,
            ← Function.iterate_succ_apply' (fastTriMap m)]
          exact hf (r + 1) hr⟩

/-- First-coordinate projection maps `extFastBiDomain m N` into `fastTriFwdDomain m`. -/
theorem fst_mem_fastTriFwdDomain_of_mem_extFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ extFastBiDomain m N) :
    p.1 ∈ fastTriFwdDomain m := by
  have hp' := mem_extFastBiDomain_iff.mp hp
  refine mem_fastTriFwdDomain_iff.mpr ⟨hp'.1.1.1, fun r ↦ ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hp'.2.1 r)
  exact Set.mem_iUnion.mpr ⟨n, fst_iterate_extFastMap r p ▸ (mem_extFastDom_iff.mp hn).2⟩

/-- Surjectivity of first-coordinate projection from `extFastBiDomain m N` onto
`fastTriFwdDomain m` ($N > 0$). -/
theorem surjOn_fst_extFastBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    Set.SurjOn Prod.fst (extFastBiDomain m N) (fastTriFwdDomain m) := by
  obtain ⟨r, hr_pos, hr_lt1, hr_eq⟩ := fast_root_exists m
  let k0 : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 else r ^ (m + 1 - i.val)
  have hk0_pos : ∀ i, 0 < k0 i := fun i ↦ by dsimp [k0]; split_ifs <;> positivity
  have hk0_last : k0 (Fin.last m) = r := by
    simp [k0, show Fin.last m ≠ 0 from by simp [Fin.ext_iff, NeZero.ne m]]
  have hk0_img : ∀ {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} {c : ℝ},
      q ∈ partSpace m N → 0 < c → q.2 = c • k0 → q ∈ extFastImg m N 0 := by
    intro q c hq hc hq2
    have hnab : q ∈ extNablaZero m N := ⟨hq, by
      rw [hq2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hk0_last,
        show k0 0 = 1 from by simp [k0]]
      exact mul_lt_mul_of_pos_left hr_lt1 hc⟩
    by_cases hm : 2 ≤ m
    · rw [mem_extFastImg_of_two_le hm]
      have hne : (affineIdxLast m).castSucc ≠ 0 :=
        Fin.ne_of_val_ne (by simp; omega)
      have hkprev : k0 (affineIdxLast m).castSucc = r ^ 2 := by
        simp only [k0, hne, ite_false, Fin.val_castSucc, affineIdxLast_val]
        congr 1; omega
      refine ⟨hnab, ?_, ?_⟩
      · simp only [hq2, Pi.smul_apply, smul_eq_mul, hkprev, Nat.cast_zero, zero_mul, sub_zero]
        positivity
      · simp only [hq2, Pi.smul_apply, smul_eq_mul, hkprev, hk0_last, Nat.cast_zero, zero_add,
          one_mul]
        nlinarith [mul_pos hc hr_pos]
    · have hm1 : m = 1 := by have := NeZero.pos m; omega
      subst hm1; rw [mem_extFastImg_one_iff]
      refine ⟨hq, ?_, ?_⟩ <;>
        simp only [hq2, Pi.smul_apply, smul_eq_mul, hk0_last, show k0 0 = 1 from by simp [k0],
          Nat.cast_zero, zero_add]
      · nlinarith
      · have hsq : r ^ 2 + r = 1 := hr_eq
        have h2r : 1 < 2 * r := by nlinarith
        nlinarith
  have hk0_inv : ∀ (lam' : Fin (m + 1) → ℝ) (c : ℝ),
      (extFastStepInv m 0 (lam', c • k0)).2 = (r * c) • k0 := fun lam' c ↦ by
    ext i; rw [extFastStepInv_def, Function.iterate_zero_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [extTriStepZeroInv_snd_zero, Pi.smul_apply, smul_eq_mul, hk0_last,
        show k0 0 = 1 from by simp [k0]]
      ring
    · rw [extTriStepZeroInv_snd_succ, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = 0
      · subst hj
        have h1 : k0 (0 : Fin m).succ = r ^ m := by
          simp only [k0, Fin.succ_ne_zero, ite_false, Fin.val_succ, Fin.val_zero, zero_add,
            Nat.add_sub_cancel]
        simp only [ite_true, Pi.smul_apply, smul_eq_mul, show k0 0 = 1 from by simp [k0],
          hk0_last, h1]
        rw [pow_succ'] at hr_eq
        rw [show c * 1 - c * r = c * (1 - r) by ring, show (1 : ℝ) - r = r * r ^ m by linarith]
        ring
      · have hjc : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
        have hsub : m + 1 - j.val = (m + 1 - (j.val + 1)) + 1 := by omega
        simp only [hj, ite_false, Pi.smul_apply, smul_eq_mul, k0, Fin.succ_ne_zero, hjc,
          Fin.val_castSucc, Fin.val_succ, hsub, pow_succ']; ring
  intro lam hlam
  have hlam' := mem_fastTriFwdDomain_iff.mp hlam
  let S : ℝ := ∑ i, lam i * k0 i
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ ↦ mul_pos (triCone_pos hlam'.1 i) (hk0_pos i)) Finset.univ_nonempty
  let c : ℝ := N / S; have hc : 0 < c := div_pos hN hS
  let p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (lam, c • k0)
  have hp_part : p ∈ partSpace m N := ⟨hlam'.1, fun i ↦ mul_pos hc (hk0_pos i), by
    have hs : ∑ i, lam i * (c • k0) i = c * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply]; ring
    exact hs.trans (div_mul_cancel₀ N hS.ne')⟩
  have hp_nab : p ∈ extNablaZero m N :=
    extFastImg_subset_extNablaZero m N 0 (hk0_img hp_part hc rfl)
  have hfwd : ∀ t : ℕ, (extFastMap m)^[t] p ∈ ⋃ n, extFastDom m N n := fun t ↦ by
    induction t with
    | zero =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hlam'.2 0)
        exact Set.mem_iUnion.mpr ⟨n, mem_extFastDom_iff.mpr ⟨hp_nab, hn⟩⟩
    | succ t ih =>
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ih
        have hnab' : (extFastMap m)^[t + 1] p ∈ extNablaZero m N := by
          rw [Function.iterate_succ_apply']
          exact extFastImg_subset_extNablaZero m N n ((extFastMap_mapsTo_branch n).1 _ hn)
        obtain ⟨n', hn'⟩ := Set.mem_iUnion.mp (hlam'.2 (t + 1))
        exact Set.mem_iUnion.mpr
          ⟨n', mem_extFastDom_iff.mpr ⟨hnab', by rwa [fst_iterate_extFastMap]⟩⟩
  have hbwd : ∀ l : ℕ, (extFastMapInv m)^[l] p ∈ extFastImg m N 0 ∧
      ((extFastMapInv m)^[l] p).2 = (r ^ l * c) • k0 := fun l ↦ by
    induction l with
    | zero => exact ⟨hk0_img hp_part hc rfl, by simp [p]⟩
    | succ l ih =>
        rw [Function.iterate_succ_apply', extFastMapInv_eq_extFastStepInv_of_mem ih.1]
        have hdom : extFastStepInv m 0 ((extFastMapInv m)^[l] p) ∈ extFastDom m N 0 :=
          extFastStepInv_mem_extFastDom ih.1
        have hsnd : (extFastStepInv m 0 ((extFastMapInv m)^[l] p)).2 = (r ^ (l + 1) * c) • k0 := by
          have hpair : (extFastMapInv m)^[l] p =
              (((extFastMapInv m)^[l] p).1, (r ^ l * c) • k0) :=
            Prod.ext rfl ih.2
          rw [hpair, hk0_inv]; ext i; simp only [Pi.smul_apply, smul_eq_mul, pow_succ']; ring
        exact ⟨hk0_img (mem_extFastDom_iff.mp hdom).1.1
          (mul_pos (pow_pos hr_pos _) hc) hsnd, hsnd⟩
  exact ⟨p, mem_extFastBiDomain_iff.mpr ⟨hp_nab, hfwd,
    fun l ↦ Set.mem_iUnion.mpr ⟨0, (hbwd l).1⟩⟩, rfl⟩

/-- On `extFastBiDomain m N`, the first-coordinate preimage of a base fast cylinder equals the
corresponding forward homogeneous fast cylinder. -/
theorem preimage_fst_fastTriCylinder_inter_extFastBiDomain (m : ℕ) [NeZero m] (N : ℝ)
    (fwd : List ℕ) :
    Prod.fst ⁻¹' fastTriCylinder m fwd ∩ extFastBiDomain m N =
      extFastCylinder m N fwd [] ∩ extFastBiDomain m N := by
  ext p; constructor
  · rintro ⟨hf, hb⟩
    exact ⟨(mem_extFastCylinder_nil_iff (mem_extFastBiDomain_iff.mp hb).1).mpr hf, hb⟩
  · rintro ⟨hc, hb⟩
    exact ⟨(mem_extFastCylinder_nil_iff (mem_extFastBiDomain_iff.mp hb).1).mp hc, hb⟩

/-- Non-vacuity: `extFastBiDomain m N` is nonempty whenever $m \ge 1$ and $N > 0$. -/
theorem nonempty_extFastBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (extFastBiDomain m N).Nonempty := by
  obtain ⟨r, hr_pos, hr_lt1, hr_eq⟩ := fast_root_exists m
  let lam : Fin (m + 1) → ℝ := fun i ↦ r ^ i.val
  have hcone : lam ∈ triCone m := by
    rw [mem_triCone_iff_succ]
    exact ⟨fun i ↦ pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (Nat.lt_succ_self i.val),
      pow_pos hr_pos m⟩
  have hdom0 : ∀ c : ℝ, 0 < c → c • lam ∈ fastTriDomain m 0 := fun c hc ↦ by
    refine mem_fastTriDomain_iff.mpr ⟨smul_mem_triCone hc hcone, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, lam, Fin.val_zero, pow_zero, val_idx1, pow_one,
        Nat.cast_zero, zero_mul, sub_zero]
      have : r ^ (m + 1) > 0 := pow_pos hr_pos (m + 1)
      nlinarith
    · simp only [Pi.smul_apply, smul_eq_mul, lam, Fin.val_zero, pow_zero, val_idx1, pow_one,
        Fin.val_last, Nat.cast_zero, zero_add, one_mul]
      have : r ^ (m + 1) < r ^ m := pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (Nat.lt_succ_self m)
      nlinarith
  have hstep : ∀ c : ℝ, 0 < c → fastTriMap m (c • lam) = (c * r) • lam := fun c hc ↦ by
    rw [fastTriMap_eq_fastTriStep_of_mem (hdom0 c hc)]
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [fastTriStep_last, Pi.smul_apply, smul_eq_mul]
      simp only [Pi.smul_apply, smul_eq_mul, lam, Fin.val_zero, pow_zero, val_idx1, pow_one,
        Fin.val_last, Nat.cast_zero, zero_mul, sub_zero]
      rw [pow_succ'] at hr_eq; nlinarith
    · rw [fastTriStep_castSucc, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]
      dsimp [lam]; rw [pow_succ]; ring
  have horb : ∀ t : ℕ, (fastTriMap m)^[t] lam = (r ^ t) • lam := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply', ih, hstep _ (pow_pos hr_pos t), pow_succ]
  have hfwd : lam ∈ fastTriFwdDomain m := mem_fastTriFwdDomain_iff.mpr
    ⟨hcone, fun t ↦ Set.mem_iUnion.mpr ⟨0, horb t ▸ hdom0 _ (pow_pos hr_pos t)⟩⟩
  obtain ⟨p, hp, _⟩ := surjOn_fst_extFastBiDomain m hN hfwd
  exact ⟨p, hp⟩

/-- Non-vacuity: every homogeneous fast cylinder `extFastCylinder m N fwd bwd` is nonempty
whenever $m \ge 1$ and $N > 0$. -/
theorem nonempty_extFastCylinder (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) (fwd bwd : List ℕ) :
    (extFastCylinder m N fwd bwd).Nonempty := by
  let u : List ℕ := bwd.reverse ++ fwd
  obtain ⟨lam, hlam⟩ := nonempty_fastTriCylinder m u
  have hcone : lam ∈ triCone m := (mem_fastTriCylinder_iff.mp hlam).1
  let k0 : Fin (m + 1) → ℝ := fun i ↦ (m + 1 : ℝ) - i.val
  have hk0 : ∀ i : Fin (m + 1), 0 < k0 i := fun i ↦ by
    have : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp [k0]; linarith
  let D : ℝ := ∑ i : Fin (m + 1), lam i * k0 i
  have hD : 0 < D := Finset.sum_pos
    (fun i _ ↦ mul_pos (triCone_pos hcone i) (hk0 i)) Finset.univ_nonempty
  let c : ℝ := N / D; have hc : 0 < c := div_pos hN hD
  let p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (lam, fun i ↦ c * k0 i)
  have hp_nab : p ∈ extNablaZero m N := ⟨⟨hcone, fun i ↦ mul_pos hc (hk0 i), by
    dsimp only [p]
    have hmul : ∀ i : Fin (m + 1), lam i * (c * k0 i) = c * (lam i * k0 i) := fun _ ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]; exact div_mul_cancel₀ N hD.ne'⟩, by
    refine mul_lt_mul_of_pos_left ?_ hc
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
    dsimp [k0]; simp only [Nat.cast_zero]; linarith⟩
  have hp_cyl : p ∈ extFastCylinder m N u [] := (mem_extFastCylinder_nil_iff hp_nab).mpr hlam
  have hshift := image_iterate_extFastMap_extFastCylinder m N u [] (k := bwd.length) (by simp [u])
  rw [show u.drop bwd.length = fwd by simp [u],
    show (u.take bwd.length).reverse ++ [] = bwd by simp [u]] at hshift
  exact ⟨(extFastMap m)^[bwd.length] p, hshift ▸ ⟨p, hp_cyl, rfl⟩⟩

end HomogeneousFastCylinders

section AffineFastCylinders

/-- Affine fast cylinder $\tilde{\triangle}_{\mathrm{fwd} \times \mathrm{bwd}}^{G,A} \subset
\tilde{\nabla}_0^A(N)$. -/
def affineFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List ℕ) :
    Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affineNablaZero m N |
    (∀ (r : ℕ) (hr : r < fwd.length), (affineFastMap m N)^[r] q ∈ affineFastDom m N fwd[r]) ∧
    (∀ (l : ℕ) (hl : l < bwd.length), (affineFastMapInv m N)^[l] q ∈ affineFastImg m N bwd[l])}
theorem affineFastCylinder_def (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List ℕ) :
    affineFastCylinder m N fwd bwd = {q ∈ affineNablaZero m N |
      (∀ (r : ℕ) (hr : r < fwd.length), (affineFastMap m N)^[r] q ∈ affineFastDom m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (affineFastMapInv m N)^[l] q ∈ affineFastImg m N bwd[l])} := (rfl)
@[simp, grind =] theorem mem_affineFastCylinder_iff {m : ℕ} [NeZero m] {N : ℝ}
    {fwd bwd : List ℕ} {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineFastCylinder m N fwd bwd ↔ q ∈ affineNablaZero m N ∧
      (∀ (r : ℕ) (hr : r < fwd.length), (affineFastMap m N)^[r] q ∈ affineFastDom m N fwd[r]) ∧
      (∀ (l : ℕ) (hl : l < bwd.length),
        (affineFastMapInv m N)^[l] q ∈ affineFastImg m N bwd[l]) := by
  rw [affineFastCylinder_def]; rfl
@[simp] theorem affineFastCylinder_nil_nil (m : ℕ) [NeZero m] (N : ℝ) :
    affineFastCylinder m N [] [] = affineNablaZero m N := by ext q; simp

/-- Exact projection correspondence for fast cylinders on $\mathcal{P}_m(N)$. -/
theorem affineProj_mem_affineFastCylinder_iff {m : ℕ} [NeZero m] {N : ℝ} {fwd bwd : List ℕ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastCylinder m N fwd bwd ↔ p ∈ extFastCylinder m N fwd bwd := by
  rw [mem_affineFastCylinder_iff, mem_extFastCylinder_iff, affineProj_mem_affineNablaZero_iff hp]
  exact and_congr_right fun _ ↦ and_congr
    (proj_iterate_pullback (π := affineProj m) (f := extFastMap m) (g := affineFastMap m N)
      (P := partSpace m N) (L := fwd.length) (U := fun k hk ↦ extFastDom m N fwd[k])
      (V := fun k hk ↦ affineFastDom m N fwd[k]) (fun _ hy ↦ affineProj_extFastMap hy)
      (fun _ _ _ hy ↦ affineProj_mem_affineFastDom_iff hy)
      (fun _ _ _ hy ↦
        (extFastImg_subset_extNablaZero m N _ ((extFastMap_mapsTo_branch _).1 _ hy)).1)
      hp)
    (proj_iterate_pullback (π := affineProj m) (f := extFastMapInv m) (g := affineFastMapInv m N)
      (P := partSpace m N) (L := bwd.length) (U := fun k hk ↦ extFastImg m N bwd[k])
      (V := fun k hk ↦ affineFastImg m N bwd[k]) (fun _ hy ↦ affineProj_extFastMapInv hy)
      (fun _ _ _ hy ↦ affineProj_mem_affineFastImg_iff hy)
      (fun _ _ _ hy ↦
        (mem_extFastDom_iff.mp ((extFastMap_mapsTo_branch _).2 _ hy)).1.1) hp)

/-- The projection $\pi$ maps every homogeneous fast cylinder onto its affine counterpart. -/
theorem image_affineProj_extFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (fwd bwd : List ℕ) :
    affineProj m '' extFastCylinder m N fwd bwd = affineFastCylinder m N fwd bwd :=
  image_proj_eq (fun _ h ↦ (mem_extFastCylinder_iff.mp h).1.1)
    (fun _ h ↦ (mem_affineFastCylinder_iff.mp h).1.1) (fun _ h ↦ affineSection_mem_partSpace h)
    (affineProj_affineSection N) (fun _ hp ↦ affineProj_mem_affineFastCylinder_iff hp)

/-- One-step image formula for affine fast cylinders under $\tilde{G}^A$. -/
theorem image_affineFastMap_affineFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : ℕ)
    (fwd bwd : List ℕ) :
    affineFastMap m N '' affineFastCylinder m N (a :: fwd) bwd =
      affineFastCylinder m N fwd (a :: bwd) :=
  image_conj_proj (image_affineProj_extFastCylinder m N _ _)
    (image_affineProj_extFastCylinder m N _ _) (fun _ h ↦ (mem_extFastCylinder_iff.mp h).1.1)
    (fun _ hp ↦ affineProj_extFastMap hp) (image_extFastMap_extFastCylinder m N a fwd bwd)

/-- One-step image formula for affine fast cylinders under $(\tilde{G}^A)^{-1}$. -/
theorem image_affineFastMapInv_affineFastCylinder (m : ℕ) [NeZero m] (N : ℝ) (a : ℕ)
    (fwd bwd : List ℕ) :
    affineFastMapInv m N '' affineFastCylinder m N fwd (a :: bwd) =
      affineFastCylinder m N (a :: fwd) bwd :=
  image_conj_proj (image_affineProj_extFastCylinder m N _ _)
    (image_affineProj_extFastCylinder m N _ _) (fun _ h ↦ (mem_extFastCylinder_iff.mp h).1.1)
    (fun _ hp ↦ affineProj_extFastMapInv hp) (image_extFastMapInv_extFastCylinder m N a fwd bwd)

/-- Multi-step affine fast cylinder shift formula for $(\tilde{G}^A)^k$
($k \le \mathrm{fwd.length}$). -/
theorem image_iterate_affineFastMap_affineFastCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List ℕ) {k : ℕ} (hk : k ≤ fwd.length) :
    (affineFastMap m N)^[k] '' affineFastCylinder m N fwd bwd =
      affineFastCylinder m N (fwd.drop k) ((fwd.take k).reverse ++ bwd) :=
  cyl_image_iterate (image_affineFastMap_affineFastCylinder m N) fwd bwd hk

/-- Multi-step inverse affine fast cylinder shift for $((\tilde{G}^A)^{-1})^k$
($k \le \mathrm{bwd.length}$). -/
theorem image_iterate_affineFastMapInv_affineFastCylinder (m : ℕ) [NeZero m] (N : ℝ)
    (fwd bwd : List ℕ) {k : ℕ} (hk : k ≤ bwd.length) :
    (affineFastMapInv m N)^[k] '' affineFastCylinder m N fwd bwd =
      affineFastCylinder m N ((bwd.take k).reverse ++ fwd) (bwd.drop k) :=
  cyl_image_iterate (C := fun b f ↦ affineFastCylinder m N f b)
    (fun a b f ↦ image_affineFastMapInv_affineFastCylinder m N a f b) bwd fwd hk

/-- The bi-infinite orbit domain of $\tilde{G}^A$ in $\tilde{\nabla}_0^A(N)$. -/
def affineFastBiDomain (m : ℕ) [NeZero m] (N : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {q ∈ affineNablaZero m N |
    (∀ r : ℕ, (affineFastMap m N)^[r] q ∈ ⋃ n, affineFastDom m N n) ∧
    (∀ l : ℕ, (affineFastMapInv m N)^[l] q ∈ ⋃ n, affineFastImg m N n)}
theorem affineFastBiDomain_def (m : ℕ) [NeZero m] (N : ℝ) :
    affineFastBiDomain m N = {q ∈ affineNablaZero m N |
      (∀ r : ℕ, (affineFastMap m N)^[r] q ∈ ⋃ n, affineFastDom m N n) ∧
      (∀ l : ℕ, (affineFastMapInv m N)^[l] q ∈ ⋃ n, affineFastImg m N n)} := (rfl)
@[simp, grind =] theorem mem_affineFastBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} :
    q ∈ affineFastBiDomain m N ↔ q ∈ affineNablaZero m N ∧
      (∀ r : ℕ, (affineFastMap m N)^[r] q ∈ ⋃ n, affineFastDom m N n) ∧
      (∀ l : ℕ, (affineFastMapInv m N)^[l] q ∈ ⋃ n, affineFastImg m N n) := by
  rw [affineFastBiDomain_def]; rfl

/-- Exact projection correspondence for fast bi-infinite domains on $\mathcal{P}_m(N)$. -/
theorem affineProj_mem_affineFastBiDomain_iff {m : ℕ} [NeZero m] {N : ℝ}
    {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)} (hp : p ∈ partSpace m N) :
    affineProj m p ∈ affineFastBiDomain m N ↔ p ∈ extFastBiDomain m N := by
  rw [mem_affineFastBiDomain_iff, mem_extFastBiDomain_iff, affineProj_mem_affineNablaZero_iff hp]
  exact and_congr_right fun _ ↦ and_congr
    (proj_iterate_pullback_all (fun _ hy ↦ affineProj_extFastMap hy)
      (fun _ hy ↦ by simp only [Set.mem_iUnion, affineProj_mem_affineFastDom_iff hy])
      (fun _ hy ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        (extFastImg_subset_extNablaZero m N n ((extFastMap_mapsTo_branch n).1 _ hn)).1) hp)
    (proj_iterate_pullback_all (fun _ hy ↦ affineProj_extFastMapInv hy)
      (fun _ hy ↦ by simp only [Set.mem_iUnion, affineProj_mem_affineFastImg_iff hy])
      (fun _ hy ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hy
        (mem_extFastDom_iff.mp ((extFastMap_mapsTo_branch n).2 _ hn)).1.1) hp)

/-- The affine projection $\pi$ maps `extFastBiDomain m N` onto `affineFastBiDomain m N`. -/
theorem image_affineProj_extFastBiDomain (m : ℕ) [NeZero m] (N : ℝ) :
    affineProj m '' extFastBiDomain m N = affineFastBiDomain m N :=
  image_proj_eq (fun _ h ↦ (mem_extFastBiDomain_iff.mp h).1.1)
    (fun _ h ↦ (mem_affineFastBiDomain_iff.mp h).1.1) (fun _ h ↦ affineSection_mem_partSpace h)
    (affineProj_affineSection N) (fun _ hp ↦ affineProj_mem_affineFastBiDomain_iff hp)

/-- `affineFastMap m N` preserves `affineFastBiDomain m N`. -/
theorem affineFastMap_mem_affineFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineFastBiDomain m N) :
    affineFastMap m N q ∈ affineFastBiDomain m N := by
  obtain ⟨p, hp, rfl⟩ := image_affineProj_extFastBiDomain m N ▸ hq
  rw [← affineProj_extFastMap (mem_extFastBiDomain_iff.mp hp).1.1]
  have hp' := extFastMap_mem_extFastBiDomain hp
  exact (affineProj_mem_affineFastBiDomain_iff (mem_extFastBiDomain_iff.mp hp').1.1).mpr hp'

/-- `affineFastMapInv m N` preserves `affineFastBiDomain m N`. -/
theorem affineFastMapInv_mem_affineFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineFastBiDomain m N) :
    affineFastMapInv m N q ∈ affineFastBiDomain m N := by
  obtain ⟨p, hp, rfl⟩ := image_affineProj_extFastBiDomain m N ▸ hq
  rw [← affineProj_extFastMapInv (mem_extFastBiDomain_iff.mp hp).1.1]
  have hp' := extFastMapInv_mem_extFastBiDomain hp
  exact (affineProj_mem_affineFastBiDomain_iff (mem_extFastBiDomain_iff.mp hp').1.1).mpr hp'

/-- $\tilde{G}^A$ restricts to a bijection on `affineFastBiDomain m N`. -/
theorem bijOn_affineFastMap_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (affineFastMap m N) (affineFastBiDomain m N) (affineFastBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ affineFastMap_mem_affineFastBiDomain)
    (fun _ ↦ affineFastMapInv_mem_affineFastBiDomain)
    (fun _ h ↦ affineFastMapInv_affineFastMap ((mem_affineFastBiDomain_iff.mp h).2.1 0))
    (fun _ h ↦ affineFastMap_affineFastMapInv ((mem_affineFastBiDomain_iff.mp h).2.2 0))

/-- $(\tilde{G}^A)^{-1}$ restricts to a bijection on `affineFastBiDomain m N`. -/
theorem bijOn_affineFastMapInv_biDomain (m : ℕ) [NeZero m] (N : ℝ) :
    Set.BijOn (affineFastMapInv m N) (affineFastBiDomain m N) (affineFastBiDomain m N) :=
  bijOn_of_inv (fun _ ↦ affineFastMapInv_mem_affineFastBiDomain)
    (fun _ ↦ affineFastMap_mem_affineFastBiDomain)
    (fun _ h ↦ affineFastMap_affineFastMapInv ((mem_affineFastBiDomain_iff.mp h).2.2 0))
    (fun _ h ↦ affineFastMapInv_affineFastMap ((mem_affineFastBiDomain_iff.mp h).2.1 0))

/-- The restriction of $\tilde{G}^A$ to `affineFastBiDomain m N` as a self-equivalence. -/
noncomputable def affineFastBiDomainEquiv (m : ℕ) [NeZero m] (N : ℝ) :
    affineFastBiDomain m N ≃ affineFastBiDomain m N where
  toFun q := ⟨affineFastMap m N q.1, affineFastMap_mem_affineFastBiDomain q.2⟩
  invFun q := ⟨affineFastMapInv m N q.1, affineFastMapInv_mem_affineFastBiDomain q.2⟩
  left_inv q :=
    Subtype.ext (affineFastMapInv_affineFastMap ((mem_affineFastBiDomain_iff.mp q.2).2.1 0))
  right_inv q :=
    Subtype.ext (affineFastMap_affineFastMapInv ((mem_affineFastBiDomain_iff.mp q.2).2.2 0))
@[simp, grind =] theorem affineFastBiDomainEquiv_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : affineFastBiDomain m N) :
    (affineFastBiDomainEquiv m N q : (Fin m → ℝ) × (Fin m → ℝ)) = affineFastMap m N q.1 := (rfl)
@[simp, grind =] theorem affineFastBiDomainEquiv_symm_apply (m : ℕ) [NeZero m] (N : ℝ)
    (q : affineFastBiDomain m N) :
    ((affineFastBiDomainEquiv m N).symm q : (Fin m → ℝ) × (Fin m → ℝ)) =
      affineFastMapInv m N q.1 := (rfl)

/-- Preimage of an affine fast cylinder with nonempty backward word on
`affineFastBiDomain m N`. -/
theorem preimage_affineFastMap_affineFastCylinder_cons_bwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : ℕ) (fwd bwd : List ℕ) :
    affineFastBiDomain m N ∩ affineFastMap m N ⁻¹' affineFastCylinder m N fwd (a :: bwd) =
      affineFastBiDomain m N ∩ affineFastCylinder m N (a :: fwd) bwd :=
  cyl_preimage_cons (image_affineFastMap_affineFastCylinder m N a fwd bwd)
    (image_affineFastMapInv_affineFastCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_affineFastBiDomain_iff.mp hbi).2.1 0) (fun _ ↦ affineFastMapInv_affineFastMap)

/-- Preimage of an affine fast cylinder with nonempty forward word under $(\tilde{G}^A)^{-1}$ on
`affineFastBiDomain m N`. -/
theorem preimage_affineFastMapInv_affineFastCylinder_cons_fwd (m : ℕ) [NeZero m] (N : ℝ)
    (a : ℕ) (fwd bwd : List ℕ) :
    affineFastBiDomain m N ∩ affineFastMapInv m N ⁻¹' affineFastCylinder m N (a :: fwd) bwd =
      affineFastBiDomain m N ∩ affineFastCylinder m N fwd (a :: bwd) :=
  cyl_preimage_cons (image_affineFastMapInv_affineFastCylinder m N a fwd bwd)
    (image_affineFastMap_affineFastCylinder m N a fwd bwd)
    (fun _ hbi ↦ (mem_affineFastBiDomain_iff.mp hbi).2.2 0) (fun _ ↦ affineFastMap_affineFastMapInv)

private lemma fst_iterate_affineFastMap {m : ℕ} [NeZero m] (N : ℝ) (r : ℕ)
    (q : (Fin m → ℝ) × (Fin m → ℝ)) :
    ((affineFastMap m N)^[r] q).1 = (affineBaseFastMap m)^[r] q.1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fst_affineFastMap, ih]

/-- First-coordinate projection maps `affineFastBiDomain m N` into `affineBaseFastFwdDomain m`. -/
theorem fst_mem_affineBaseFastFwdDomain_of_mem_affineFastBiDomain {m : ℕ} [NeZero m] {N : ℝ}
    {q : (Fin m → ℝ) × (Fin m → ℝ)} (hq : q ∈ affineFastBiDomain m N) :
    q.1 ∈ affineBaseFastFwdDomain m := by
  have hq' := mem_affineFastBiDomain_iff.mp hq
  refine mem_affineBaseFastFwdDomain_iff.mpr ⟨hq'.1.1.1, fun r ↦ ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hq'.2.1 r)
  exact Set.mem_iUnion.mpr ⟨n, fst_iterate_affineFastMap N r q ▸ (mem_affineFastDom_iff.mp hn).2⟩

/-- Surjectivity of first-coordinate projection from `affineFastBiDomain m N` onto
`affineBaseFastFwdDomain m` ($N > 0$). -/
theorem surjOn_fst_affineFastBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    Set.SurjOn Prod.fst (affineFastBiDomain m N) (affineBaseFastFwdDomain m) := by
  intro t ht
  have hcone : Fin.cons (1 : ℝ) t ∈ triCone m :=
    cons_one_mem_triCone_iff.mpr (mem_affineBaseFastFwdDomain_iff.mp ht).1
  have hfwd : Fin.cons (1 : ℝ) t ∈ fastTriFwdDomain m :=
    (baseProj_mem_affineBaseFastFwdDomain_iff hcone).mp (by rwa [baseProj_cons_one])
  obtain ⟨p, hp, hp1⟩ := surjOn_fst_extFastBiDomain m hN hfwd
  refine ⟨affineProj m p,
    (affineProj_mem_affineFastBiDomain_iff (mem_extFastBiDomain_iff.mp hp).1.1).mpr hp, ?_⟩
  ext i; simp only [affineProj_fst, hp1, Fin.cons_succ, Fin.cons_zero, div_one]

/-- On `affineFastBiDomain m N`, the first-coordinate preimage of a base affine fast cylinder
equals the corresponding forward affine fast cylinder. -/
theorem preimage_fst_affineBaseFastCylinder_inter_affineFastBiDomain (m : ℕ) [NeZero m] (N : ℝ)
    (fwd : List ℕ) :
    Prod.fst ⁻¹' affineBaseFastCylinder m fwd ∩ affineFastBiDomain m N =
      affineFastCylinder m N fwd [] ∩ affineFastBiDomain m N := by
  ext q; constructor
  · rintro ⟨hf, hb⟩
    have hq_nab := (mem_affineFastBiDomain_iff.mp hb).1
    refine ⟨mem_affineFastCylinder_iff.mpr ⟨hq_nab, fun r hr ↦ ?_, fun _ hl ↦ by simp at hl⟩, hb⟩
    induction r with
    | zero =>
        exact mem_affineFastDom_iff.mpr
          ⟨hq_nab, by simpa using (mem_affineBaseFastCylinder_iff.mp hf).2 0 hr⟩
    | succ r ih =>
        have hr' := ih (Nat.lt_of_succ_lt hr)
        rw [Function.iterate_succ_apply']
        refine mem_affineFastDom_iff.mpr ⟨affineFastImg_subset_affineNablaZero m N fwd[r]
          (affineFastMap_eq_step_of_mem hr' ▸ affineFastStep_mem_affineFastImg hr'), ?_⟩
        rw [fst_affineFastMap, fst_iterate_affineFastMap]
        have h := (mem_affineBaseFastCylinder_iff.mp hf).2 (r + 1) hr
        rwa [Function.iterate_succ_apply'] at h
  · rintro ⟨hc, hb⟩
    have hc' := mem_affineFastCylinder_iff.mp hc
    exact ⟨mem_affineBaseFastCylinder_iff.mpr ⟨hc'.1.1.1, fun r hr ↦
      fst_iterate_affineFastMap N r q ▸ (mem_affineFastDom_iff.mp (hc'.2.1 r hr)).2⟩, hb⟩

/-- Non-vacuity: `affineFastBiDomain m N` is nonempty whenever $m \ge 1$ and $N > 0$. -/
theorem nonempty_affineFastBiDomain (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    (affineFastBiDomain m N).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_extFastBiDomain m hN
  exact ⟨affineProj m p,
    (affineProj_mem_affineFastBiDomain_iff (mem_extFastBiDomain_iff.mp hp).1.1).mpr hp⟩

/-- Non-vacuity: every affine fast cylinder `affineFastCylinder m N fwd bwd` is nonempty
whenever $m \ge 1$ and $N > 0$. -/
theorem nonempty_affineFastCylinder (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N)
    (fwd bwd : List ℕ) : (affineFastCylinder m N fwd bwd).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_extFastCylinder m hN fwd bwd
  exact ⟨affineProj m p,
    (affineProj_mem_affineFastCylinder_iff (mem_extFastCylinder_iff.mp hp).1.1).mpr hp⟩

end AffineFastCylinders

section ShiftFormulaCounterexamples

/-- Counterexample to the printed off-by-one homogeneous fast cylinder shift formula at $k = 1$. -/
theorem extFastCylinder_shift_sourceFormula_counterexample (m : ℕ) [NeZero m] {N : ℝ}
    (hN : 0 < N) :
    Disjoint (extFastMap m '' extFastCylinder m N [0, 1] [0])
        (extFastCylinder m N [] [1, 0, 0]) ∧
      (extFastMap m '' extFastCylinder m N [0, 1] [0]).Nonempty ∧
      extFastMap m '' extFastCylinder m N [0, 1] [0] ≠ extFastCylinder m N [] [1, 0, 0] :=
  shift_counterexample (image_extFastMap_extFastCylinder m N 0 [1] [0])
    (pairwise_disjoint_extFastImg m N (by norm_num : (0 : ℕ) ≠ 1))
    (fun _ h ↦ by simpa using (mem_extFastCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (fun _ h ↦ by simpa using (mem_extFastCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (nonempty_extFastCylinder m hN [1] [0, 0])

/-- Counterexample to the printed off-by-one affine fast cylinder shift formula at $k = 1$. -/
theorem affineFastCylinder_shift_sourceFormula_counterexample (m : ℕ) [NeZero m] {N : ℝ}
    (hN : 0 < N) :
    Disjoint (affineFastMap m N '' affineFastCylinder m N [0, 1] [0])
        (affineFastCylinder m N [] [1, 0, 0]) ∧
      (affineFastMap m N '' affineFastCylinder m N [0, 1] [0]).Nonempty ∧
      affineFastMap m N '' affineFastCylinder m N [0, 1] [0] ≠
        affineFastCylinder m N [] [1, 0, 0] :=
  shift_counterexample (image_affineFastMap_affineFastCylinder m N 0 [1] [0])
    (pairwise_disjoint_affineFastImg m N (by norm_num : (0 : ℕ) ≠ 1))
    (fun _ h ↦ by simpa using (mem_affineFastCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (fun _ h ↦ by simpa using (mem_affineFastCylinder_iff.mp h).2.2 0 (Nat.zero_lt_succ _))
    (nonempty_affineFastCylinder m hN [1] [0, 0])

end ShiftFormulaCounterexamples

attribute [nolint defsWithUnderscore]
  fastTriFwdDomain fastTriCylinder extFastCylinder extFastBiDomain extFastBiDomainEquiv
  affineBaseFastFwdDomain affineBaseFastCylinder affineFastCylinder affineFastBiDomain
  affineFastBiDomainEquiv

end Papers.arxiv_2606_28014
