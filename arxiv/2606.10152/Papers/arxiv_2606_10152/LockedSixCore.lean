module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10152.LockedSixPlanar

import PaperLib.Topology.Path.Arc

/-!
# Triangulation Cell Operations, Face Characterization, and `15`-Vertex Core

This module finishes the general cell-complex operations (`ValidCellDecomp.doPrism`,
`ValidCellDecomp.spliceSub`, `ValidCellDecomp.isPlanarDrawing`,
`ValidCellDecomp.faces_characterization`) on top of `Papers.arxiv_2606_10152.LockedSixPlanar`
and certifies the `15`-vertex `ℤ/3`-symmetric core triangulation `validCellDecomp_core` for
Section 3 of `arXiv:2606.10152`.

## Main declarations

- `Papers.arxiv_2606_10152.ValidCellDecomp.doPrism`
- `Papers.arxiv_2606_10152.ValidCellDecomp.spliceSub`
- `Papers.arxiv_2606_10152.ValidCellDecomp.isPlanarDrawing`
- `Papers.arxiv_2606_10152.ValidCellDecomp.faces_characterization`
- `Papers.arxiv_2606_10152.CoreVertex`, `Papers.arxiv_2606_10152.rot120`,
  `Papers.arxiv_2606_10152.corePlacement`, `Papers.arxiv_2606_10152.coreIntVerts`,
  `Papers.arxiv_2606_10152.coreIntEdges`, `Papers.arxiv_2606_10152.coreTris`,
  `Papers.arxiv_2606_10152.validCellDecomp_core`
-/

public section

namespace Papers.arxiv_2606_10152

open Complex Function Set SimpleGraph

/-! ### 1. Prism, Splice, Planar Drawing, and Face Characterization -/

private lemma list_perm_3_interleave {α : Type*} (X1 X2 X3 Y1 Y2 Y3 : List α) :
    ((X1 ++ X2 ++ X3) ++ (Y1 ++ Y2 ++ Y3)).Perm ((X1 ++ Y1) ++ (X2 ++ Y2) ++ (X3 ++ Y3)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left X1 ?_
  have h1 : (X2 ++ (X3 ++ (Y1 ++ (Y2 ++ Y3)))).Perm (Y1 ++ (X2 ++ (X3 ++ (Y2 ++ Y3)))) := by
    have ha : (X2 ++ X3 ++ Y1).Perm (Y1 ++ (X2 ++ X3)) := List.perm_append_comm
    simpa only [List.append_assoc] using ha.append_right (Y2 ++ Y3)
  refine h1.trans (List.Perm.append_left Y1 (List.Perm.append_left X2 ?_))
  have ha : (X3 ++ Y2).Perm (Y2 ++ X3) := List.perm_append_comm
  simpa only [List.append_assoc] using ha.append_right Y3

/-- Subdivides the head triangle `(a₀, a₁, a₂)` by shrinking toward its centroid to `(b₀, b₁, b₂)`
with scale factor `α ∈ (0, 1)` and adding the `7`-triangle prism collar. -/
lemma ValidCellDecomp.doPrism {V : Type*} {ν : V → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {a₀ a₁ a₂ b₀ b₁ b₂ : V} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL ((a₀, a₁, a₂) :: TL))
    (hb₀ : b₀ ∉ VL) (hb₁ : b₁ ∉ VL) (hb₂ : b₂ ∉ VL)
    (hne01 : b₀ ≠ b₁) (hne12 : b₁ ≠ b₂) (hne20 : b₂ ≠ b₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₀ : ν b₀ = (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂) +
      α • (ν a₀ - (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂)))
    (hp₁ : ν b₁ = (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂) +
      α • (ν a₁ - (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂)))
    (hp₂ : ν b₂ = (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂) +
      α • (ν a₂ - (1 / 3 : ℝ) • (ν a₀ + ν a₁ + ν a₂))) :
    ValidCellDecomp ν S (b₂ :: b₁ :: b₀ :: VL)
      ((a₀, b₂) :: (b₀, b₂) :: (b₁, b₂) :: (a₁, b₁) :: (a₂, b₁) :: (b₀, b₁) ::
        (a₀, b₀) :: (a₁, b₀) :: (a₂, b₂) :: EL)
      ((b₀, b₁, b₂) :: (a₂, a₀, b₂) :: (a₀, b₀, b₂) :: (b₁, a₂, b₂) ::
        (a₁, a₂, b₁) :: (b₀, a₁, b₁) :: (a₀, a₁, b₀) :: TL) := by
  obtain ⟨hori, he01, he12, _⟩ := h.tris_valid (a₀, a₁, a₂) List.mem_cons_self
  have ha₀V : a₀ ∈ VL := he01.elim (fun hm ↦ (h.edges_valid _ hm).1)
    fun hm ↦ (h.edges_valid _ hm).2.1
  have ha₁V : a₁ ∈ VL := he01.elim (fun hm ↦ (h.edges_valid _ hm).2.1)
    fun hm ↦ (h.edges_valid _ hm).1
  have ha₂V : a₂ ∈ VL := he12.elim (fun hm ↦ (h.edges_valid _ hm).2.1)
    fun hm ↦ (h.edges_valid _ hm).1
  have bary_ori : ∀ {w₀ w₁ w₂ : ℂ} (x1 x2 y1 y2 z1 z2 c : ℝ),
      w₀ = (1 - x1 - x2) • ν a₀ + x1 • ν a₁ + x2 • ν a₂ →
      w₁ = (1 - y1 - y2) • ν a₀ + y1 • ν a₁ + y2 • ν a₂ →
      w₂ = (1 - z1 - z2) • ν a₀ + z1 • ν a₁ + z2 • ν a₂ →
      0 < c → (y1 - x1) * (z2 - x2) - (y2 - x2) * (z1 - x1) = c →
      0 < triOrient w₀ w₁ w₂ := by
    intro w₀ w₁ w₂ x1 x2 y1 y2 z1 z2 c hw₀ hw₁ hw₂ hc hdet
    have ho_eq : triOrient w₀ w₁ w₂ = c * triOrient (ν a₀) (ν a₁) (ν a₂) := by
      rw [hw₀, hw₁, hw₂, ← hdet]
      simp only [triOrient_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [ho_eq]; exact mul_pos hc hori
  have hb₀_lin : ν b₀ = (1 - (1 - α) / 3 - (1 - α) / 3) • ν a₀ + ((1 - α) / 3) • ν a₁ +
      ((1 - α) / 3) • ν a₂ := by rw [hp₀]; apply Complex.ext <;> simp <;> ring
  have hb₁_lin : ν b₁ = (1 - (1 + 2 * α) / 3 - (1 - α) / 3) • ν a₀ + ((1 + 2 * α) / 3) • ν a₁ +
      ((1 - α) / 3) • ν a₂ := by rw [hp₁]; apply Complex.ext <;> simp <;> ring
  have hb₂_lin : ν b₂ = (1 - (1 - α) / 3 - (1 + 2 * α) / 3) • ν a₀ + ((1 - α) / 3) • ν a₁ +
      ((1 + 2 * α) / 3) • ν a₂ := by rw [hp₂]; apply Complex.ext <;> simp <;> ring
  have ha₀_lin : ν a₀ = (1 - 0 - 0 : ℝ) • ν a₀ + (0 : ℝ) • ν a₁ + (0 : ℝ) • ν a₂ := by simp
  have ha₁_lin : ν a₁ = (1 - 1 - 0 : ℝ) • ν a₀ + (1 : ℝ) • ν a₁ + (0 : ℝ) • ν a₂ := by simp
  have ha₂_lin : ν a₂ = (1 - 0 - 1 : ℝ) • ν a₀ + (0 : ℝ) • ν a₁ + (1 : ℝ) • ν a₂ := by simp
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have s1 := h.insertPt hb₀
    (bary_ori _ _ _ _ _ _ ((1 + 2 * α) / 3) hb₀_lin ha₁_lin ha₂_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ ((1 - α) / 3) ha₀_lin hb₀_lin ha₂_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ ((1 - α) / 3) ha₀_lin ha₁_lin hb₀_lin (by positivity) (by ring))
  have s1' := s1.permT (List.Perm.swap (a₁, a₂, b₀) (a₀, a₁, b₀) _)
  have hb₁_not : b₁ ∉ b₀ :: VL := by simp [hne01.symm, hb₁]
  have s2 := s1'.insertPt hb₁_not
    (bary_ori _ _ _ _ _ _ (α * (2 + α) / 3)
      hb₁_lin ha₂_lin hb₀_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ (α * (1 - α) / 3)
      ha₁_lin hb₁_lin hb₀_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ ((1 - α) / 3) ha₁_lin ha₂_lin hb₁_lin (by positivity) (by ring))
  have s2'' := s2.permT (List.Perm.swap (a₂, b₀, b₁) (a₁, a₂, b₁) _)
  have hb₂_not : b₂ ∉ b₁ :: b₀ :: VL := by simp [hne12.symm, hne20, hb₂]
  have s3 := s2''.insertPt hb₂_not
    (bary_ori _ _ _ _ _ _ (α ^ 2) hb₂_lin hb₀_lin hb₁_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ (α * (1 - α) / 3) ha₂_lin hb₂_lin hb₁_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ (α * (1 - α) / 3) ha₂_lin hb₀_lin hb₂_lin (by positivity) (by ring))
  have hpE : ((a₂, b₂) :: (b₀, b₂) :: (b₁, b₂) :: (a₁, b₁) :: (a₂, b₁) :: (b₀, b₁) ::
      (a₀, b₀) :: (a₁, b₀) :: (a₂, b₀) :: EL).Perm
      ((a₂, b₀) :: (b₀, b₂) :: (b₁, b₂) :: (a₁, b₁) :: (a₂, b₁) :: (b₀, b₁) ::
        (a₀, b₀) :: (a₁, b₀) :: (a₂, b₂) :: EL) := by
    let M : List (V × V) := [(b₀, b₂), (b₁, b₂), (a₁, b₁), (a₂, b₁), (b₀, b₁), (a₀, b₀), (a₁, b₀)]
    change ((a₂, b₂) :: (M ++ (a₂, b₀) :: EL)).Perm ((a₂, b₀) :: (M ++ (a₂, b₂) :: EL))
    have h1 : (M ++ (a₂, b₀) :: EL).Perm ((a₂, b₀) :: (M ++ EL)) := List.perm_middle
    have h2 : (M ++ (a₂, b₂) :: EL).Perm ((a₂, b₂) :: (M ++ EL)) := List.perm_middle
    exact (List.Perm.cons (a₂, b₂) h1).trans
      ((List.Perm.swap (a₂, b₀) (a₂, b₂) (M ++ EL)).trans (List.Perm.cons (a₂, b₀) h2.symm))
  have hpT : ((a₂, b₀, b₂) :: (b₀, b₁, b₂) :: (b₁, a₂, b₂) :: (a₁, a₂, b₁) ::
      (b₀, a₁, b₁) :: (a₀, a₁, b₀) :: (a₂, a₀, b₀) :: TL).Perm
      ((a₂, a₀, b₀) :: (a₂, b₀, b₂) :: (b₀, b₁, b₂) :: (b₁, a₂, b₂) ::
        (a₁, a₂, b₁) :: (b₀, a₁, b₁) :: (a₀, a₁, b₀) :: TL) := by
    let M : List (V × V × V) :=
      [(b₀, b₁, b₂), (b₁, a₂, b₂), (a₁, a₂, b₁), (b₀, a₁, b₁), (a₀, a₁, b₀)]
    change ((a₂, b₀, b₂) :: (M ++ (a₂, a₀, b₀) :: TL)).Perm
      ((a₂, a₀, b₀) :: (a₂, b₀, b₂) :: (M ++ TL))
    exact (List.Perm.cons (a₂, b₀, b₂) List.perm_middle).trans
      (List.Perm.swap (a₂, a₀, b₀) (a₂, b₀, b₂) (M ++ TL))
  have s4 := (s3.permE hpE).permT hpT
  have ha₀b₂_ne : a₀ ≠ b₂ := fun e ↦ hb₂ (e ▸ ha₀V)
  have ha₀b₂_not : s(a₀, b₂) ∉ ((b₀, b₂) :: (b₁, b₂) :: (a₁, b₁) :: (a₂, b₁) ::
      (b₀, b₁) :: (a₀, b₀) :: (a₁, b₀) :: (a₂, b₂) :: EL).map (fun p ↦ s(p.1, p.2)) := by
    have ha₂a₀ : a₂ ≠ a₀ := (ne_of_triOrient_pos hori).2.2
    have ha₁a₀ : a₁ ≠ a₀ := (ne_of_triOrient_pos hori).1.symm
    have hb₀a₀ : b₀ ≠ a₀ := fun e ↦ hb₀ (e ▸ ha₀V)
    have hb₁a₀ : b₁ ≠ a₀ := fun e ↦ hb₁ (e ▸ ha₀V)
    have hnot_pair : ∀ {u w : V}, s(a₀, b₂) = s(u, w) →
        (u ≠ a₀ ∧ u ≠ b₂) ∨ (w ≠ a₀ ∧ w ≠ b₂) → False := by
      rintro u w heq (⟨hu1, hu2⟩ | ⟨hw1, hw2⟩) <;>
        rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hu1 e1.symm
      · exact hu2 e2.symm
      · exact hw2 e2.symm
      · exact hw1 e1.symm
    have ha₁_not : a₁ ≠ a₀ ∧ a₁ ≠ b₂ := ⟨ha₁a₀, fun e ↦ hb₂ (e ▸ ha₁V)⟩
    have ha₂_not : a₂ ≠ a₀ ∧ a₂ ≠ b₂ := ⟨ha₂a₀, fun e ↦ hb₂ (e ▸ ha₂V)⟩
    have hb₀_not : b₀ ≠ a₀ ∧ b₀ ≠ b₂ := ⟨hb₀a₀, hne20.symm⟩
    have hb₁_not : b₁ ≠ a₀ ∧ b₁ ≠ b₂ := ⟨hb₁a₀, hne12⟩
    intro hm
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | hm
    · exact hnot_pair h1 (.inl hb₀_not)
    · exact hnot_pair h1 (.inl hb₁_not)
    · exact hnot_pair h1 (.inl ha₁_not)
    · exact hnot_pair h1 (.inl ha₂_not)
    · exact hnot_pair h1 (.inl hb₀_not)
    · exact hnot_pair h1 (.inr hb₀_not)
    · exact hnot_pair h1 (.inl ha₁_not)
    · exact hnot_pair h1 (.inl ha₂_not)
    · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      obtain ⟨hp1, hp2, _⟩ := h.edges_valid p hp
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hb₂ hp2, hb₂ hp1]
  have s5 := s4.flipQuad ha₀b₂_ne ha₀b₂_not
    (bary_ori _ _ _ _ _ _ ((1 - α) / 3) ha₂_lin ha₀_lin hb₂_lin (by positivity) (by ring))
    (bary_ori _ _ _ _ _ _ (α * (1 - α) / 3) ha₀_lin hb₀_lin hb₂_lin (by positivity) (by ring))
  have hpT2 : ((a₂, a₀, b₂) :: (a₀, b₀, b₂) :: (b₀, b₁, b₂) :: (b₁, a₂, b₂) ::
      (a₁, a₂, b₁) :: (b₀, a₁, b₁) :: (a₀, a₁, b₀) :: TL).Perm
      ((b₀, b₁, b₂) :: (a₂, a₀, b₂) :: (a₀, b₀, b₂) :: (b₁, a₂, b₂) ::
        (a₁, a₂, b₁) :: (b₀, a₁, b₁) :: (a₀, a₁, b₀) :: TL) :=
    (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  exact s5.permT hpT2

/-- Replaces a triangle `(f a₀, f a₁, f a₂)` at the head of `TL` with a certified sub-triangulation
of `closedTriSet (μ a₀) (μ a₁) (μ a₂)` that leaves the outer boundary edges untouched. -/
lemma ValidCellDecomp.spliceSub {V W : Type*} {ν : V → ℂ} {μ : W → ℂ} {S : Set ℂ}
    {VL : List V} {EL : List (V × V)} {TL : List (V × V × V)}
    {a₀ a₁ a₂ : W} {WL_int : List W} {EL_int : List (W × W)} {TL_sub : List (W × W × W)}
    (f : W → V) (h : ValidCellDecomp ν S VL EL ((f a₀, f a₁, f a₂) :: TL))
    (hf : Injective f)
    (hsub : ValidCellDecomp μ (closedTriSet (μ a₀) (μ a₁) (μ a₂))
      (WL_int ++ [a₀, a₁, a₂]) (EL_int ++ [(a₀, a₁), (a₁, a₂), (a₂, a₀)]) TL_sub)
    (hfresh : ∀ w ∈ WL_int, f w ∉ VL)
    (hmap : ∀ w : W, ν (f w) = μ w) :
    ValidCellDecomp ν S (WL_int.map f ++ VL)
      (EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL)
      (TL_sub.map (fun t ↦ (f t.1, f t.2.1, f t.2.2)) ++ TL) := by
  obtain ⟨hori₀, he01, he12, he20⟩ := h.tris_valid (f a₀, f a₁, f a₂) List.mem_cons_self
  have hori_μ : 0 < triOrient (μ a₀) (μ a₁) (μ a₂) := by simpa [← hmap] using hori₀
  have hnd_sub := hsub.nodup_V
  rw [List.nodup_append] at hnd_sub
  have hnd_WL : WL_int.Nodup := hnd_sub.1
  have hEL_sub_nd := hsub.edges_nodup
  rw [List.map_append, List.nodup_append] at hEL_sub_nd
  have hW_mem : ∀ w ∈ WL_int ++ [a₀, a₁, a₂], f w ∈ WL_int.map f ++ VL := fun w hw ↦ by
    rcases List.mem_append.mp hw with hw' | hw'
    · exact List.mem_append_left _ (List.mem_map_of_mem hw')
    · refine List.mem_append_right _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl
      · exact he01.elim (fun hm ↦ (h.edges_valid _ hm).1) fun hm ↦ (h.edges_valid _ hm).2.1
      · exact he12.elim (fun hm ↦ (h.edges_valid _ hm).1) fun hm ↦ (h.edges_valid _ hm).2.1
      · exact he20.elim (fun hm ↦ (h.edges_valid _ hm).1) fun hm ↦ (h.edges_valid _ hm).2.1
  have hnot_sym : ∀ p ∈ EL_int,
      s(f p.1, f p.2) ∉ EL.map (fun q ↦ s(q.1, q.2)) := by
    rintro ⟨w1, w2⟩ hp hm
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
    obtain ⟨hq1, hq2, _⟩ := h.edges_valid q hq
    have hfnot : ∀ w ∈ WL_int, ∀ u ∈ VL, f w ≠ u := fun w hw u hu he ↦ hfresh w hw (he ▸ hu)
    rcases hsub.edges_valid (w1, w2) (List.mem_append_left _ hp) with ⟨hp1, hp2, hwne⟩
    have hdisj_bdy := hEL_sub_nd.2.2 s(w1, w2) (List.mem_map_of_mem hp)
    have hnb : w1 ∈ WL_int ∨ w2 ∈ WL_int := by
      by_contra hno; push Not at hno
      have hp1b := (List.mem_append.mp hp1).resolve_left hno.1
      have hp2b := (List.mem_append.mp hp2).resolve_left hno.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1b hp2b
      rcases hp1b with rfl | rfl | rfl <;> rcases hp2b with rfl | rfl | rfl
      · exact hwne rfl
      · exact (hdisj_bdy _ (by simp) rfl).elim
      · exact (hdisj_bdy _ (by simp) Sym2.eq_swap).elim
      · exact (hdisj_bdy _ (by simp) Sym2.eq_swap).elim
      · exact hwne rfl
      · exact (hdisj_bdy _ (by simp) rfl).elim
      · exact (hdisj_bdy _ (by simp) rfl).elim
      · exact (hdisj_bdy _ (by simp) Sym2.eq_swap).elim
      · exact hwne rfl
    rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases hnb with hw | hw
      · exact hfnot w1 hw q.1 hq1 e1.symm
      · exact hfnot w2 hw q.2 hq2 e2.symm
    · rcases hnb with hw | hw
      · exact hfnot w1 hw q.2 hq2 e2.symm
      · exact hfnot w2 hw q.1 hq1 e1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd_WL.map hf, h.nodup_V, fun u hu v hv he ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact hfresh w hw (he ▸ hv)
  · intro q hq
    rcases List.mem_append.mp hq with hq' | hq'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
      obtain ⟨hp1, hp2, hpne⟩ := hsub.edges_valid p (List.mem_append_left _ hp)
      exact ⟨hW_mem p.1 hp1, hW_mem p.2 hp2, fun e ↦ hpne (hf e)⟩
    · obtain ⟨h1, h2, hne⟩ := h.edges_valid q hq'
      exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2, hne⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨?_, h.edges_nodup, ?_⟩
    · rw [List.map_map]
      have hid : ((fun q : V × V ↦ s(q.1, q.2)) ∘ fun p : W × W ↦ (f p.1, f p.2)) =
          Sym2.map f ∘ (fun p : W × W ↦ s(p.1, p.2)) := by funext p; rfl
      rw [hid, ← List.map_map]
      exact hEL_sub_nd.1.map (Sym2.map.injective hf)
    · intro e1 he1 e2 he2 heq
      subst heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hnot_sym p hp he2
  · intro t ht
    have liftL : ∀ {x y : W}, ((x, y) ∈ EL_int ++ [(a₀, a₁), (a₁, a₂), (a₂, a₀)] ∨
        (y, x) ∈ EL_int ++ [(a₀, a₁), (a₁, a₂), (a₂, a₀)]) →
        (f x, f y) ∈ EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL ∨
          (f y, f x) ∈ EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL := by
      intro x y hE
      have one_side : ∀ {u v : W}, (u, v) ∈ EL_int ++ [(a₀, a₁), (a₁, a₂), (a₂, a₀)] →
          (f u, f v) ∈ EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL ∨
            (f v, f u) ∈ EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL := by
        intro u v huv
        rcases List.mem_append.mp huv with hm | hm
        · exact .inl (List.mem_append_left _ (List.mem_map_of_mem hm))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h_eq | h_eq | h_eq <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h_eq
          · exact he01.imp (List.mem_append_right _) (List.mem_append_right _)
          · exact he12.imp (List.mem_append_right _) (List.mem_append_right _)
          · exact he20.imp (List.mem_append_right _) (List.mem_append_right _)
      rcases hE with hm | hm
      · exact one_side hm
      · exact (one_side hm).symm
    rcases List.mem_append.mp ht with ht' | ht'
    · obtain ⟨t', ht'm, rfl⟩ := List.mem_map.mp ht'
      obtain ⟨ho, e1, e2, e3⟩ := hsub.tris_valid t' ht'm
      exact ⟨by simpa only [hmap] using ho, liftL e1, liftL e2, liftL e3⟩
    · obtain ⟨ho, e1, e2, e3⟩ := h.tris_valid t (List.mem_cons_of_mem _ ht')
      exact ⟨ho, e1.imp (List.mem_append_right _) (List.mem_append_right _),
        e2.imp (List.mem_append_right _) (List.mem_append_right _),
        e3.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  · let BW : List CellPiece := [.pt (μ a₀), .pt (μ a₁), .pt (μ a₂),
      .seg (μ a₀) (μ a₁), .seg (μ a₁) (μ a₂), .seg (μ a₂) (μ a₀)]
    let I : List CellPiece := WL_int.map (fun w ↦ .pt (μ w)) ++
      EL_int.map (fun p ↦ .seg (μ p.1) (μ p.2)) ++
      TL_sub.map (fun t ↦ .tri (μ t.1) (μ t.2.1) (μ t.2.2))
    let PV_in : List CellPiece := WL_int.map (fun w ↦ .pt (μ w))
    let PV_bd : List CellPiece := [a₀, a₁, a₂].map (fun w ↦ .pt (μ w))
    let PE_in : List CellPiece := EL_int.map (fun p ↦ .seg (μ p.1) (μ p.2))
    let PE_bd : List CellPiece := [(a₀, a₁), (a₁, a₂), (a₂, a₀)].map (fun p ↦ .seg (μ p.1) (μ p.2))
    let PT_in : List CellPiece := TL_sub.map (fun t ↦ .tri (μ t.1) (μ t.2.1) (μ t.2.2))
    have hperm_sub : ((PV_in ++ PV_bd) ++ (PE_in ++ PE_bd) ++ PT_in).Perm (BW ++ I) := by
      have hp1 : ((PV_in ++ PV_bd) ++ (PE_in ++ PE_bd) ++ PT_in).Perm
          ((PV_in ++ PE_in ++ PT_in) ++ (PV_bd ++ PE_bd ++ [])) := by
        simpa only [List.append_nil] using
          (list_perm_3_interleave PV_in PE_in PT_in PV_bd PE_bd []).symm
      have hp2 : ((PV_in ++ PE_in ++ PT_in) ++ (PV_bd ++ PE_bd ++ [])).Perm
          ((PV_bd ++ PE_bd) ++ (PV_in ++ PE_in ++ PT_in)) := by
        simpa only [List.append_nil] using
          (List.perm_append_comm : ((PV_in ++ PE_in ++ PT_in) ++ (PV_bd ++ PE_bd)).Perm
            ((PV_bd ++ PE_bd) ++ (PV_in ++ PE_in ++ PT_in)))
      have hp3 : ((PV_bd ++ PE_bd) ++ (PV_in ++ PE_in ++ PT_in)).Perm (BW ++ I) := by
        simp only [PV_bd, PE_bd, List.map_cons, List.map_nil, BW, I, PV_in, PE_in, PT_in,
          List.append_assoc]
        exact List.Perm.refl _
      exact hp1.trans (hp2.trans hp3)
    have hsub_dec := hsub.decomp
    simp only [List.map_append] at hsub_dec
    have hBI := (isDisjointUnion_perm hperm_sub).mp hsub_dec
    have hBtri : IsDisjointUnion (closedTriSet (μ a₀) (μ a₁) (μ a₂))
        (BW ++ [.tri (μ a₀) (μ a₁) (μ a₂)]) := closedTriSet_init_decomp hori_μ
    obtain ⟨huBI, hdBI⟩ := isDisjointUnion_iff.mp hBI
    obtain ⟨huBtri, hdBtri⟩ := isDisjointUnion_iff.mp hBtri
    rw [List.pairwise_append] at hdBI hdBtri
    have hU_eq : (⋃ x ∈ I, x.toSet) = openTriSet (μ a₀) (μ a₁) (μ a₂) := by
      have hdiff_set : ∀ (L : List CellPiece),
          (⋃ x ∈ BW ++ L, x.toSet) = closedTriSet (μ a₀) (μ a₁) (μ a₂) →
          (BW ++ L).Pairwise (fun x y ↦ Disjoint x.toSet y.toSet) →
          (⋃ x ∈ L, x.toSet) = closedTriSet (μ a₀) (μ a₁) (μ a₂) \ (⋃ b ∈ BW, b.toSet) := by
        intro L huL hdL
        rw [List.pairwise_append] at hdL
        ext z; simp only [mem_sdiff, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, hxL, hzx⟩
          refine ⟨huL ▸ mem_iUnion₂.mpr ⟨x, List.mem_append_right BW hxL, hzx⟩, ?_⟩
          rintro ⟨b, hbB, hzb⟩
          exact Set.disjoint_left.mp (hdL.2.2 b hbB x hxL) hzb hzx
        · rintro ⟨hzS, hznot⟩
          rw [← huL] at hzS
          obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzS
          rcases List.mem_append.mp hp with hpB | hpL
          · exact (hznot ⟨p, hpB, hzp⟩).elim
          · exact ⟨p, hpL, hzp⟩
      have h1 := hdiff_set I huBI (List.pairwise_append.mpr hdBI)
      have h2 := hdiff_set [.tri (μ a₀) (μ a₁) (μ a₂)] huBtri (List.pairwise_append.mpr hdBtri)
      simpa only [List.mem_singleton, iUnion_iUnion_eq_left, CellPiece.toSet_tri] using
        h1.trans h2.symm
    have hI_disj : IsDisjointUnion (openTriSet (ν (f a₀)) (ν (f a₁)) (ν (f a₂))) I := by
      simp only [hmap]
      exact isDisjointUnion_iff.mpr ⟨hU_eq, hdBI.2.1⟩
    let rest : List CellPiece :=
      VL.map (fun w ↦ .pt (ν w)) ++ EL.map (fun p ↦ .seg (ν p.1) (ν p.2)) ++
        TL.map (fun t ↦ .tri (ν t.1) (ν t.2.1) (ν t.2.2))
    have hperm_old : (VL.map (fun w ↦ CellPiece.pt (ν w)) ++
        EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)) ++
        ((f a₀, f a₁, f a₂) :: TL).map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))).Perm
        ([CellPiece.tri (ν (f a₀)) (ν (f a₁)) (ν (f a₂))] ++ rest) := by
      simp only [rest, List.map_cons, List.singleton_append]
      simpa only [List.append_assoc] using
        (List.perm_middle (a := CellPiece.tri (ν (f a₀)) (ν (f a₁)) (ν (f a₂)))
          (l₁ := VL.map (fun w ↦ CellPiece.pt (ν w)) ++
            EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)))
          (l₂ := TL.map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))))
    have hAL := (isDisjointUnion_perm hperm_old).mp h.decomp
    have htri_set : (⋃ x ∈ [CellPiece.tri (ν (f a₀)) (ν (f a₁)) (ν (f a₂))], x.toSet) =
        openTriSet (ν (f a₀)) (ν (f a₁)) (ν (f a₂)) := by
      ext z; simp only [List.mem_singleton, mem_iUnion, exists_prop, exists_eq_left,
        CellPiece.toSet_tri]
    have hBL := isDisjointUnion_replace (htri_set.symm ▸ hI_disj) hAL
    have hI_map : I =
        (WL_int.map f).map (fun w ↦ .pt (ν w)) ++
        (EL_int.map (fun p ↦ (f p.1, f p.2))).map (fun p ↦ .seg (ν p.1) (ν p.2)) ++
        (TL_sub.map (fun t ↦ (f t.1, f t.2.1, f t.2.2))).map
          (fun t ↦ .tri (ν t.1) (ν t.2.1) (ν t.2.2)) := by
      simp only [I, List.map_map, Function.comp_def, hmap]
    have hperm_new : (I ++ rest).Perm
        ((WL_int.map f ++ VL).map (fun w ↦ CellPiece.pt (ν w)) ++
          (EL_int.map (fun p ↦ (f p.1, f p.2)) ++ EL).map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)) ++
          (TL_sub.map (fun t ↦ (f t.1, f t.2.1, f t.2.2)) ++ TL).map
            (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))) := by
      rw [hI_map]
      simp only [List.map_append]
      exact list_perm_3_interleave _ _ _ _ _ _
    exact (isDisjointUnion_perm hperm_new).mp hBL

/-- A complete `ValidCellDecomp` on all vertices of `V` certifies a straight-line planar drawing
`(ν, fun u v _ ↦ _root_.Path.segment (ν u) (ν v))`. -/
theorem ValidCellDecomp.isPlanarDrawing {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {S : Set ℂ} {VL : List V} {EL : List (V × V)} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL TL)
    (hV_all : ∀ v : V, v ∈ VL)
    (hAdj : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ EL ∨ (v, u) ∈ EL) :
    G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  obtain ⟨_, hd⟩ := isDisjointUnion_iff.mp h.decomp
  rw [List.pairwise_append] at hd
  rcases hd with ⟨hdVE, _, _⟩
  rw [List.pairwise_append] at hdVE
  rcases hdVE with ⟨hdV, hdE, hcrossVE⟩
  rw [List.pairwise_map] at hdV hdE
  have hinj_ν : Injective ν := by
    intro u v huv
    by_contra hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hV_all u)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hV_all v)
    have hij : i ≠ j := fun e ↦ hne (by subst e; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hdisj := (List.pairwise_iff_getElem.mp hdV) i j hi hj hlt
      rw [CellPiece.toSet_pt, CellPiece.toSet_pt] at hdisj
      exact Set.disjoint_singleton.mp hdisj huv
    · have hdisj := (List.pairwise_iff_getElem.mp hdV) j i hj hi hlt
      rw [CellPiece.toSet_pt, CellPiece.toSet_pt] at hdisj
      exact Set.disjoint_singleton.mp hdisj huv.symm
  refine (isPlanarDrawing_iff (G := G) (ν := ν)
    (γ := fun u v _ ↦ _root_.Path.segment (ν u) (ν v))).mpr ⟨hinj_ν, ?_, ?_, ?_, ?_⟩
  · intro u v hadj
    exact _root_.Path.segment_injective_of_ne fun heq ↦ hadj.ne (hinj_ν heq)
  · intro u v _
    simpa only [_root_.Path.segment_symm] using
      _root_.Path.symm_range (_root_.Path.segment (ν u) (ν v))
  · intro u v hadj w hmem
    have hwV : CellPiece.pt (ν w) ∈ VL.map (fun x ↦ CellPiece.pt (ν x)) :=
      List.mem_map_of_mem (hV_all w)
    have hw_mem : ν w ∈ (CellPiece.pt (ν w)).toSet := by simp
    rcases (hAdj u v).mp hadj with hm | hm
    · have heE : CellPiece.seg (ν u) (ν v) ∈ EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)) :=
        List.mem_map_of_mem hm
      have hseg : ν w ∈ (CellPiece.seg (ν u) (ν v)).toSet := by
        rw [CellPiece.toSet_seg, openSegSet_eq]; exact hmem
      exact Set.disjoint_left.mp (hcrossVE _ hwV _ heE) hw_mem hseg
    · have heE : CellPiece.seg (ν v) (ν u) ∈ EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2)) :=
        List.mem_map_of_mem hm
      have hseg : ν w ∈ (CellPiece.seg (ν v) (ν u)).toSet := by
        rw [CellPiece.toSet_seg, openSegSet_comm, openSegSet_eq]; exact hmem
      exact Set.disjoint_left.mp (hcrossVE _ hwV _ heE) hw_mem hseg
  · intro u v u' v' hadj hadj' hne_sym
    have find_idx : ∀ x y : V, G.Adj x y →
        ∃ i : Fin EL.length, s(EL[i.1].1, EL[i.1].2) = s(x, y) ∧
          openSegSet (ν EL[i.1].1) (ν EL[i.1].2) = openSegSet (ν x) (ν y) := by
      intro x y hxy
      rcases (hAdj x y).mp hxy with hm | hm
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨i, hi⟩, by rw [heq], by rw [heq]⟩
      · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
        exact ⟨⟨i, hi⟩, by rw [heq, Sym2.eq_swap], by rw [heq, openSegSet_comm]⟩
    obtain ⟨i, hsi, hoi⟩ := find_idx u v hadj
    obtain ⟨j, hsj, hoj⟩ := find_idx u' v' hadj'
    have hij : i.1 ≠ j.1 := fun e ↦ by
      have heij : i = j := Fin.ext e
      subst heij
      exact hne_sym (hsi.symm.trans hsj)
    have hd_open : Disjoint (openSegSet (ν u) (ν v)) (openSegSet (ν u') (ν v')) := by
      rw [← hoi, ← hoj]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · simpa only [CellPiece.toSet_seg] using
          (List.pairwise_iff_getElem.mp hdE) i.1 j.1 i.2 j.2 hlt
      · simpa only [CellPiece.toSet_seg] using
          ((List.pairwise_iff_getElem.mp hdE) j.1 i.1 j.2 i.2 hlt).symm
    simpa only [openSegSet_eq] using hd_open

private lemma ValidCellDecomp.planarDrawingSet_eq {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {S : Set ℂ} {VL : List V} {EL : List (V × V)} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν S VL EL TL)
    (hV_all : ∀ v : V, v ∈ VL)
    (hAdj : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ EL ∨ (v, u) ∈ EL) :
    planarDrawingSet G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) =
      S \ (⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2)) := by
  let P_VE := VL.map (fun v ↦ CellPiece.pt (ν v)) ++
    EL.map (fun p ↦ CellPiece.seg (ν p.1) (ν p.2))
  let P_T := TL.map (fun t ↦ CellPiece.tri (ν t.1) (ν t.2.1) (ν t.2.2))
  have hdraw_eq : planarDrawingSet G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) =
      ⋃ x ∈ P_VE, x.toSet := by
    ext z
    simp only [P_VE, mem_planarDrawingSet_iff, List.mem_append, List.mem_map, mem_iUnion,
      exists_prop]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨u, v, hadj, hz⟩)
      · exact ⟨.pt (ν v), .inl ⟨v, hV_all v, rfl⟩, by simp⟩
      · have hz' : z ∈ ({ν u, ν v} : Set ℂ) ∪ openSegSet (ν u) (ν v) := by
          rw [← closedSegSet_eq_openSegSet_union, closedSegSet_eq]; exact hz
        rcases hz' with (rfl | rfl) | hzo
        · exact ⟨.pt (ν u), .inl ⟨u, hV_all u, rfl⟩, by simp⟩
        · exact ⟨.pt (ν v), .inl ⟨v, hV_all v, rfl⟩, by simp⟩
        · rcases (hAdj u v).mp hadj with hm | hm
          · exact ⟨.seg (ν u) (ν v), .inr ⟨(u, v), hm, rfl⟩, by simpa using hzo⟩
          · exact ⟨.seg (ν v) (ν u), .inr ⟨(v, u), hm, rfl⟩, by
              rw [CellPiece.toSet_seg, openSegSet_comm]; exact hzo⟩
    · rintro ⟨x, ⟨v, _, rfl⟩ | ⟨⟨u, v⟩, hm, rfl⟩, hzx⟩
      · simp only [CellPiece.toSet_pt, mem_singleton_iff] at hzx
        exact .inl ⟨v, hzx.symm⟩
      · have hadj : G.Adj u v := (hAdj u v).mpr (.inl hm)
        refine .inr ⟨u, v, hadj, ?_⟩
        rw [← closedSegSet_eq, closedSegSet_eq_openSegSet_union]
        exact .inr (by simpa using hzx)
  obtain ⟨hu, hd⟩ := isDisjointUnion_iff.mp h.decomp
  change (⋃ x ∈ P_VE ++ P_T, x.toSet) = S at hu
  change (P_VE ++ P_T).Pairwise (fun x y ↦ Disjoint x.toSet y.toSet) at hd
  rw [List.pairwise_append] at hd
  rcases hd with ⟨_, _, hcross⟩
  have hT_eq : (⋃ x ∈ P_T, x.toSet) = ⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2) := by
    ext z; simp [P_T]
  rw [hdraw_eq, ← hu, ← hT_eq]
  ext z
  simp only [List.mem_append, mem_sdiff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, hzx⟩
    refine ⟨⟨x, .inl hx, hzx⟩, ?_⟩
    rintro ⟨y, hy, hzy⟩
    exact Set.disjoint_left.mp (hcross x hx y hy) hzx hzy
  · rintro ⟨⟨x, hx | hx, hzx⟩, hnot⟩
    · exact ⟨x, hx, hzx⟩
    · exact (hnot ⟨x, hx, hzx⟩).elim

private lemma connectedComponentIn_eq_of_open_compl {A U : Set ℂ}
    (hUA : U ⊆ A) (hU_open : IsOpen U) (hcompl_open : IsOpen (A \ U))
    (hU_conn : IsConnected U) {x : ℂ} (hx : x ∈ U) :
    connectedComponentIn A x = U := by
  refine Subset.antisymm ?_ (hU_conn.isPreconnected.subset_connectedComponentIn hx hUA)
  intro y hy
  by_contra hyU
  have hsub : connectedComponentIn A x ⊆ U ∪ (A \ U) :=
    (connectedComponentIn_subset A x).trans fun z hz ↦ by
      by_cases hzU : z ∈ U; exacts [.inl hzU, .inr ⟨hz, hzU⟩]
  obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_connectedComponentIn U (A \ U) hU_open hcompl_open
    hsub ⟨x, mem_connectedComponentIn (hUA hx), hx⟩
    ⟨y, hy, connectedComponentIn_subset A x hy, hyU⟩
  exact hw2.2 hw1

/-- Every bounded face of a `ValidCellDecomp` of `closedTriSet (ν a₀) (ν a₁) (ν a₂)` is an open
Euclidean triangle `openTriSet (ν a) (ν b) (ν d)` bounded by a `3`-clique `{a, b, d}` of `G`, and
`(closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ` is an unbounded outer face. -/
theorem ValidCellDecomp.faces_characterization {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {a₀ a₁ a₂ : V} {VL : List V} {EL : List (V × V)} {TL : List (V × V × V)}
    (h : ValidCellDecomp ν (closedTriSet (ν a₀) (ν a₁) (ν a₂)) VL EL TL)
    (hori₀ : 0 < triOrient (ν a₀) (ν a₁) (ν a₂))
    (hV_all : ∀ v : V, v ∈ VL)
    (hAdj : ∀ u v : V, G.Adj u v ↔ (u, v) ∈ EL ∨ (v, u) ∈ EL) :
    let D := planarDrawingSet G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    (∀ f : ConnectedComponents ↥Dᶜ, Bornology.IsBounded (faceSet D f) →
      ∃ a b d : V, G.IsClique {a, b, d} ∧ 0 < triOrient (ν a) (ν b) (ν d) ∧
        faceSet D f = openTriSet (ν a) (ν b) (ν d) ∧
        frontier (faceSet D f) =
          closedSegSet (ν a) (ν b) ∪ closedSegSet (ν b) (ν d) ∪ closedSegSet (ν d) (ν a)) ∧
    (∃ f_ext : ConnectedComponents ↥Dᶜ, ¬ Bornology.IsBounded (faceSet D f_ext)) := by
  intro D
  have hD_eq : D = closedTriSet (ν a₀) (ν a₁) (ν a₂) \
      (⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2)) :=
    h.planarDrawingSet_eq hV_all hAdj
  have hT_sub_S : (⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2)) ⊆
      closedTriSet (ν a₀) (ν a₁) (ν a₂) := by
    obtain ⟨hu, _⟩ := isDisjointUnion_iff.mp h.decomp
    intro z hz
    rw [← hu]
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨.tri (ν t.1) (ν t.2.1) (ν t.2.2), ?_, by simpa using hzt⟩
    exact List.mem_append_right _ (List.mem_map_of_mem ht)
  have hDc_eq : Dᶜ = (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ ∪
      (⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2)) := by
    ext z
    simp only [D, hD_eq, mem_compl_iff, mem_sdiff, mem_union]
    by_cases hzT : z ∈ ⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2)
    · simp [hzT, hT_sub_S hzT]
    · simp [hzT]
  obtain ⟨hconn_ext, hunbdd_ext⟩ := isConnected_compl_closedTriSet hori₀
  have hopen_ext : IsOpen (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ :=
    (isClosed_closedTriSet hori₀).isOpen_compl
  have hcomp_ext : ∀ x ∈ (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ,
      connectedComponentIn Dᶜ x = (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ := by
    intro x hx
    refine connectedComponentIn_eq_of_open_compl (hDc_eq ▸ subset_union_left) hopen_ext ?_
      hconn_ext hx
    have hdiff : Dᶜ \ (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ =
        ⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2) := by
      ext z; simp only [hDc_eq, mem_sdiff, mem_union, mem_compl_iff, not_not]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (not_not.mpr h2), fun hz ↦ ⟨.inr hz, hT_sub_S hz⟩⟩
    rw [hdiff]
    exact isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ isOpen_openTriSet (h.tris_valid t ht).1
  have hcomp_tri : ∀ (i : ℕ) (hi : i < TL.length),
      ∀ x ∈ openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2),
        connectedComponentIn Dᶜ x = openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2) := by
    intro i hi x hx
    have hi_mem : TL[i] ∈ TL := List.getElem_mem hi
    have hori_i : 0 < triOrient (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2) :=
      (h.tris_valid TL[i] hi_mem).1
    have hsub_Dc : openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2) ⊆ Dᶜ := by
      rw [hDc_eq]; exact fun z hz ↦ .inr (mem_iUnion₂.mpr ⟨TL[i], hi_mem, hz⟩)
    refine connectedComponentIn_eq_of_open_compl hsub_Dc (isOpen_openTriSet hori_i) ?_
      isConnected_openTriSet hx
    obtain ⟨_, hd⟩ := isDisjointUnion_iff.mp h.decomp
    rw [List.pairwise_append] at hd
    have hdT := hd.2.1
    rw [List.pairwise_map] at hdT
    have hdiff : Dᶜ \ openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2) =
        (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ ∪
          ⋃ (j : Fin TL.length) (_ : j.1 ≠ i),
            openTriSet (ν TL[j].1) (ν TL[j].2.1) (ν TL[j].2.2) := by
      ext z
      simp only [hDc_eq, mem_sdiff, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hz_ext | ⟨t, ht, hzt⟩, hnot_i⟩
        · exact .inl hz_ext
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
          have hji : (⟨j, hj⟩ : Fin TL.length).1 ≠ i := fun e ↦ hnot_i (by subst e; exact hzt)
          exact .inr ⟨⟨j, hj⟩, hji, hzt⟩
      · rintro (hz_ext | ⟨j, hji, hzj⟩)
        · refine ⟨.inl hz_ext, fun hzi ↦ hz_ext (hT_sub_S (mem_iUnion₂.mpr ⟨TL[i], hi_mem, hzi⟩))⟩
        · refine ⟨.inr ⟨TL[j], List.getElem_mem j.2, hzj⟩, fun hzi ↦ ?_⟩
          rcases lt_or_gt_of_ne hji with hlt | hlt
          · have hdij := (List.pairwise_iff_getElem.mp hdT) j.1 i j.2 hi hlt
            rw [CellPiece.toSet_tri, CellPiece.toSet_tri] at hdij
            exact Set.disjoint_left.mp hdij hzj hzi
          · have hdij := (List.pairwise_iff_getElem.mp hdT) i j.1 hi j.2 hlt
            rw [CellPiece.toSet_tri, CellPiece.toSet_tri] at hdij
            exact Set.disjoint_left.mp hdij hzi hzj
    rw [hdiff]
    refine hopen_ext.union (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ?_)
    exact isOpen_openTriSet (h.tris_valid TL[j] (List.getElem_mem j.2)).1
  refine ⟨?_, ?_⟩
  · intro f hbdd
    obtain ⟨x, hxDc, rfl, hface_eq⟩ := exists_faceSet_eq_connectedComponentIn f
    have hx_cases : x ∈ (closedTriSet (ν a₀) (ν a₁) (ν a₂))ᶜ ∨
        x ∈ ⋃ t ∈ TL, openTriSet (ν t.1) (ν t.2.1) (ν t.2.2) := by
      rwa [← mem_union, ← hDc_eq]
    rcases hx_cases with hx_ext | hx_T
    · rw [hface_eq, hcomp_ext x hx_ext] at hbdd
      exact (hunbdd_ext hbdd).elim
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx_T
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      have hface_tri : faceSet D (ConnectedComponents.mk ⟨x, hxDc⟩) =
          openTriSet (ν TL[i].1) (ν TL[i].2.1) (ν TL[i].2.2) := by
        rw [hface_eq, hcomp_tri i hi x hxt]
      obtain ⟨hori_i, e1, e2, e3⟩ := h.tris_valid TL[i] (List.getElem_mem hi)
      have hadj12 : G.Adj TL[i].1 TL[i].2.1 := (hAdj _ _).mpr e1
      have hadj23 : G.Adj TL[i].2.1 TL[i].2.2 := (hAdj _ _).mpr e2
      have hadj31 : G.Adj TL[i].2.2 TL[i].1 := (hAdj _ _).mpr e3
      refine ⟨TL[i].1, TL[i].2.1, TL[i].2.2, ?_, hori_i, hface_tri, ?_⟩
      · intro u hu v hv huv
        simp only [mem_insert_iff, mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact hadj12
        · exact hadj31.symm
        · exact hadj12.symm
        · exact (huv rfl).elim
        · exact hadj23
        · exact hadj31
        · exact hadj23.symm
        · exact (huv rfl).elim
      · rw [hface_tri, frontier_openTriSet hori_i]
  · obtain ⟨x₀, hx₀⟩ := hconn_ext.nonempty
    have hx₀D : x₀ ∈ Dᶜ := by rw [hDc_eq]; exact .inl hx₀
    refine ⟨ConnectedComponents.mk ⟨x₀, hx₀D⟩, ?_⟩
    rw [faceSet_mk hx₀D, hcomp_ext x₀ hx₀]
    exact hunbdd_ext

/-! ### 2. The `15`-Vertex `ℤ/3`-Symmetric Core Triangulation -/

/-- The `15` core vertices (`5` orbits of size `3` under `120°` rotation). -/
inductive CoreVertex : Type
  | R0 (c : Fin 3)
  | R1 (c : Fin 3)
  | Y0 (c : Fin 3)
  | Y1 (c : Fin 3)
  | Y2 (c : Fin 3)
  deriving DecidableEq

/-- `120°`-order-`3` unimodular lattice rotation `(x, y) ↦ (-y, x - y)` in `ℂ`. -/
def rot120 (z : ℂ) : ℂ := ⟨-z.im, z.re - z.im⟩

@[simp]
lemma rot120_apply (z : ℂ) : rot120 z = ⟨-z.im, z.re - z.im⟩ := by rfl

lemma triOrient_rot120 (a b c : ℂ) :
    triOrient (rot120 a) (rot120 b) (rot120 c) = triOrient a b c := by
  simp only [triOrient_apply, rot120_apply]; ring

/-- Exact integer lattice coordinates of the `15` core vertices. -/
def coreCoords : CoreVertex → ℤ × ℤ
  | .R0 c => Nat.iterate (fun p : ℤ × ℤ ↦ (-p.2, p.1 - p.2)) c.1 (4, 0)
  | .R1 c => Nat.iterate (fun p : ℤ × ℤ ↦ (-p.2, p.1 - p.2)) c.1 (2, -3)
  | .Y0 c => Nat.iterate (fun p : ℤ × ℤ ↦ (-p.2, p.1 - p.2)) c.1 (8, 16)
  | .Y1 c => Nat.iterate (fun p : ℤ × ℤ ↦ (-p.2, p.1 - p.2)) c.1 (-2, 14)
  | .Y2 c => Nat.iterate (fun p : ℤ × ℤ ↦ (-p.2, p.1 - p.2)) c.1 (-64, -64)

/-- Integer `2 × 2` orientation determinant of three core vertices. -/
def coreOrientInt (a b d : CoreVertex) : ℤ :=
  let pa := coreCoords a; let pb := coreCoords b; let pd := coreCoords d
  (pb.1 - pa.1) * (pd.2 - pa.2) - (pb.2 - pa.2) * (pd.1 - pa.1)

/-- Straight-line placement of the `15` core vertices in `ℂ`. -/
def corePlacement (v : CoreVertex) : ℂ :=
  ⟨((coreCoords v).1 : ℝ), ((coreCoords v).2 : ℝ)⟩

lemma coreOrient_pos {a b d : CoreVertex} (h : 0 < coreOrientInt a b d) :
    0 < triOrient (corePlacement a) (corePlacement b) (corePlacement d) := by
  have heq : (coreOrientInt a b d : ℝ) =
      triOrient (corePlacement a) (corePlacement b) (corePlacement d) := by
    simp only [coreOrientInt, triOrient_apply, corePlacement]
    push_cast; ring
  rw [← heq]; exact Int.cast_pos.mpr h

/-- Interior `12` vertices of the `15`-vertex core complex. -/
def coreIntVerts : List CoreVertex :=
  [.R0 0, .R0 1, .R0 2, .R1 0, .R1 1, .R1 2,
   .Y0 0, .Y0 1, .Y0 2, .Y1 0, .Y1 1, .Y1 2]

/-- Interior `36` oriented edges of the `15`-vertex core complex. -/
def coreIntEdges : List (CoreVertex × CoreVertex) :=
  [(.Y2 1, .Y1 1), (.R0 2, .Y0 2), (.Y0 2, .Y1 1),
   (.R0 2, .R1 0), (.Y2 2, .Y1 2), (.Y2 0, .Y1 0),
   (.Y1 1, .Y0 1), (.Y1 0, .Y0 0), (.Y1 2, .Y0 2),
   (.Y1 1, .R1 2), (.R1 2, .Y0 1), (.Y1 0, .R1 1),
   (.R1 1, .Y0 0), (.Y1 2, .R1 0), (.R0 0, .Y1 2),
   (.Y2 1, .Y1 2), (.Y0 0, .Y1 2), (.Y2 0, .Y1 1),
   (.R0 2, .Y1 1), (.R0 1, .Y1 0), (.Y2 2, .Y1 0),
   (.Y0 1, .Y1 0), (.Y2 1, .Y0 2), (.R1 0, .Y0 2),
   (.Y2 0, .Y0 1), (.R0 1, .Y0 1), (.Y2 2, .Y0 0),
   (.R0 0, .Y0 0), (.R0 1, .R1 2), (.R0 2, .R1 2),
   (.R0 0, .R1 1), (.R0 1, .R1 1), (.R0 0, .R1 0),
   (.R0 0, .R0 2), (.R0 1, .R0 2), (.R0 0, .R0 1)]

/-- The `25` positively-oriented triangles of the `15`-vertex core complex; the first `3`
are the tube base triangles `(.R1 (c+1), .R0 c, .Y0 c)`. -/
def coreTris : List (CoreVertex × CoreVertex × CoreVertex) :=
  [(.R1 1, .R0 0, .Y0 0), (.R1 2, .R0 1, .Y0 1), (.R1 0, .R0 2, .Y0 2),
   (.Y2 0, .Y2 1, .Y1 1), (.Y2 1, .Y0 2, .Y1 1), (.R0 2, .Y1 1, .Y0 2),
   (.R0 0, .R0 2, .R1 0), (.Y2 1, .Y2 2, .Y1 2), (.Y2 2, .Y0 0, .Y1 2),
   (.Y2 2, .Y2 0, .Y1 0), (.Y2 0, .Y0 1, .Y1 0), (.Y2 0, .Y1 1, .Y0 1),
   (.Y1 1, .R1 2, .Y0 1), (.Y2 2, .Y1 0, .Y0 0), (.Y1 0, .R1 1, .Y0 0),
   (.Y2 1, .Y1 2, .Y0 2), (.Y1 2, .R1 0, .Y0 2), (.Y1 1, .R0 2, .R1 2),
   (.Y1 0, .R0 1, .R1 1), (.Y1 2, .R0 0, .R1 0), (.Y0 0, .R0 0, .Y1 2),
   (.Y0 1, .R0 1, .Y1 0), (.R0 2, .R0 1, .R1 2), (.R0 1, .R0 0, .R1 1),
   (.R0 0, .R0 1, .R0 2)]

private def unrotTri (r : Fin 3) (a b d : CoreVertex) : CoreVertex × CoreVertex × CoreVertex :=
  match r with
  | 0 => (a, b, d)
  | 1 => (d, a, b)
  | 2 => (b, d, a)

private lemma insertCoreStep {S : Set ℂ} {VL : List CoreVertex}
    {EL : List (CoreVertex × CoreVertex)} {TL : List (CoreVertex × CoreVertex × CoreVertex)}
    (a b d v : CoreVertex) (h : ValidCellDecomp corePlacement S VL EL TL)
    (hp : (a, b, d) ∈ TL := by decide) (hv : v ∉ VL := by decide)
    (ho1 : 0 < coreOrientInt v b d := by decide)
    (ho2 : 0 < coreOrientInt a v d := by decide)
    (ho3 : 0 < coreOrientInt a b v := by decide) :
    ValidCellDecomp corePlacement S (v :: VL) ((a, v) :: (b, v) :: (d, v) :: EL)
      ((a, b, v) :: (b, d, v) :: (d, a, v) :: TL.erase (a, b, d)) :=
  (h.permT (List.perm_cons_erase hp)).insertPt hv
    (coreOrient_pos ho1) (coreOrient_pos ho2) (coreOrient_pos ho3)

private lemma flipCoreStep {S : Set ℂ} {VL : List CoreVertex}
    {EL : List (CoreVertex × CoreVertex)} {TL : List (CoreVertex × CoreVertex × CoreVertex)}
    (a b g d : CoreVertex) (r1 r2 : Fin 3)
    (h : ValidCellDecomp corePlacement S VL EL TL)
    (he : (a, g) ∈ EL := by decide)
    (ht1 : unrotTri r1 a b g ∈ TL := by decide)
    (ht2 : unrotTri r2 a g d ∈ TL.erase (unrotTri r1 a b g) := by decide)
    (hbd : b ≠ d := by decide)
    (hnot : s(b, d) ∉ (EL.erase (a, g)).map (fun p ↦ s(p.1, p.2)) := by decide)
    (ho1 : 0 < coreOrientInt a b d := by decide)
    (ho2 : 0 < coreOrientInt b g d := by decide) :
    ValidCellDecomp corePlacement S VL ((b, d) :: EL.erase (a, g))
      ((a, b, d) :: (b, g, d) :: (TL.erase (unrotTri r1 a b g)).erase (unrotTri r2 a g d)) := by
  have h1 := (h.permE (List.perm_cons_erase he)).permT (List.perm_cons_erase ht1)
  have h1' : ValidCellDecomp corePlacement S VL ((a, g) :: EL.erase (a, g))
      ((a, b, g) :: TL.erase (unrotTri r1 a b g)) := by
    fin_cases r1
    · exact h1
    · exact h1.rotTri
    · exact h1.rotTri.rotTri
  have h2 := h1'.permT (List.Perm.cons _ (List.perm_cons_erase ht2))
  have h2' : ValidCellDecomp corePlacement S VL ((a, g) :: EL.erase (a, g))
      ((a, b, g) :: (a, g, d) :: (TL.erase (unrotTri r1 a b g)).erase (unrotTri r2 a g d)) := by
    have hs := h2.permT (List.Perm.swap (unrotTri r2 a g d) (a, b, g) _)
    fin_cases r2
    · exact hs.permT (List.Perm.swap (a, b, g) (a, g, d) _)
    · exact hs.rotTri.permT (List.Perm.swap (a, b, g) (a, g, d) _)
    · exact hs.rotTri.rotTri.permT (List.Perm.swap (a, b, g) (a, g, d) _)
  exact h2'.flipQuad hbd hnot (coreOrient_pos ho1) (coreOrient_pos ho2)

/-- Certified Euclidean straight-line cell decomposition of `closedTriSet Y2_0 Y2_1 Y2_2` into
the `15` core vertices, `39` edges, and `25` positively-oriented triangles. -/
theorem validCellDecomp_core :
    ValidCellDecomp corePlacement
      (closedTriSet (corePlacement (.Y2 0)) (corePlacement (.Y2 1)) (corePlacement (.Y2 2)))
      (coreIntVerts ++ [.Y2 0, .Y2 1, .Y2 2])
      (coreIntEdges ++ [(.Y2 0, .Y2 1), (.Y2 1, .Y2 2), (.Y2 2, .Y2 0)])
      coreTris := by
  have h0 : ValidCellDecomp corePlacement
      (closedTriSet (corePlacement (.Y2 0)) (corePlacement (.Y2 1)) (corePlacement (.Y2 2)))
      [.Y2 0, .Y2 1, .Y2 2] [(.Y2 0, .Y2 1), (.Y2 1, .Y2 2), (.Y2 2, .Y2 0)]
      [(.Y2 0, .Y2 1, .Y2 2)] :=
    ValidCellDecomp.initTri (by decide) (by decide) (by decide) (coreOrient_pos (by decide))
  have c1 := insertCoreStep (.Y2 0) (.Y2 1) (.Y2 2) (.R0 0) h0
  have c2 := insertCoreStep (.Y2 2) (.Y2 0) (.R0 0) (.R0 1) c1
  have c3 := insertCoreStep (.Y2 0) (.R0 0) (.R0 1) (.R0 2) c2
  have c4 := insertCoreStep (.Y2 0) (.Y2 1) (.R0 0) (.R1 0) c3
  have c5 := insertCoreStep (.R0 0) (.Y2 2) (.R0 1) (.R1 1) c4
  have c6 := insertCoreStep (.R0 1) (.Y2 0) (.R0 2) (.R1 2) c5
  have c7 := insertCoreStep (.Y2 1) (.Y2 2) (.R0 0) (.Y0 0) c6
  have c8 := insertCoreStep (.Y2 2) (.Y2 0) (.R0 1) (.Y0 1) c7
  have c9 := insertCoreStep (.Y2 0) (.Y2 1) (.R1 0) (.Y0 2) c8
  have c10 := insertCoreStep (.R0 1) (.Y2 2) (.Y0 1) (.Y1 0) c9
  have c11 := insertCoreStep (.Y2 0) (.R0 0) (.R0 2) (.Y1 1) c10
  have c12 := insertCoreStep (.R0 0) (.Y2 1) (.Y0 0) (.Y1 2) c11
  have c13 := flipCoreStep (.Y2 1) (.Y1 2) (.R0 0) (.R1 0) 1 0 c12
  have c14 := flipCoreStep (.Y2 2) (.R1 1) (.R0 0) (.Y0 0) 1 0 c13
  have c15 := flipCoreStep (.Y2 2) (.Y1 0) (.R0 1) (.R1 1) 1 0 c14
  have c16 := flipCoreStep (.Y2 0) (.R1 2) (.R0 1) (.Y0 1) 1 0 c15
  have c17 := flipCoreStep (.Y2 0) (.Y1 1) (.R0 2) (.R1 2) 1 0 c16
  have c18 := flipCoreStep (.Y2 1) (.Y1 2) (.R1 0) (.Y0 2) 0 0 c17
  have c19 := flipCoreStep (.Y2 2) (.Y1 0) (.R1 1) (.Y0 0) 0 0 c18
  have c20 := flipCoreStep (.Y2 0) (.Y1 1) (.R1 2) (.Y0 1) 0 0 c19
  have c21 := flipCoreStep (.Y2 2) (.Y2 0) (.Y0 1) (.Y1 0) 0 0 c20
  have c22 := flipCoreStep (.Y2 1) (.Y2 2) (.Y0 0) (.Y1 2) 0 0 c21
  have c23 := flipCoreStep (.Y2 0) (.R1 0) (.R0 0) (.Y1 1) 1 0 c22
  have c24 := flipCoreStep (.R0 0) (.R0 2) (.Y1 1) (.R1 0) 0 1 c23
  have c25 := flipCoreStep (.Y2 0) (.Y0 2) (.R1 0) (.Y1 1) 1 0 c24
  have c26 := flipCoreStep (.R1 0) (.R0 2) (.Y1 1) (.Y0 2) 2 1 c25
  have c27 := flipCoreStep (.Y2 0) (.Y2 1) (.Y0 2) (.Y1 1) 0 0 c26
  exact ((c27.permV (by decide)).permE (by decide)).permT (by decide)

/-- Equivalence between `CoreVertex` and `Fin 5 × Fin 3`. -/
def coreEquiv : CoreVertex ≃ Fin 5 × Fin 3 where
  toFun
    | .R0 c => (0, c) | .R1 c => (1, c) | .Y0 c => (2, c) | .Y1 c => (3, c) | .Y2 c => (4, c)
  invFun
    | (0, c) => .R0 c | (1, c) => .R1 c | (2, c) => .Y0 c | (3, c) => .Y1 c | (4, c) => .Y2 c
  left_inv v := by cases v <;> rfl
  right_inv p := by rcases p with ⟨i, c⟩; fin_cases i <;> rfl

/-- Finite-type instance for `CoreVertex`. -/
scoped instance instFintypeCoreVertex : Fintype CoreVertex := Fintype.ofEquiv _ coreEquiv.symm

lemma card_coreVertex : Fintype.card CoreVertex = 15 := by
  rw [Fintype.card_congr coreEquiv]; decide

/-- The core triangulation has positive orientation on each of the three tube base triangles
`(.R1 (c + 1), .R0 c, .Y0 c)`. -/
lemma coreOrient_tubeBase (c : Fin 3) :
    0 < triOrient (corePlacement (.R1 (c + 1))) (corePlacement (.R0 c))
      (corePlacement (.Y0 c)) := by
  fin_cases c <;> exact coreOrient_pos (by decide)

/-- The three outer core vertices `Y2 0`, `Y2 1`, `Y2 2` sum to `0` in `ℂ`. -/
lemma corePlacement_Y2_sum :
    corePlacement (.Y2 0) + corePlacement (.Y2 1) + corePlacement (.Y2 2) = 0 := by
  apply Complex.ext <;> simp [corePlacement, coreCoords]

/-- The outer core triangle `(Y2 0, Y2 1, Y2 2)` is positively oriented. -/
lemma coreOrient_Y2 :
    0 < triOrient (corePlacement (.Y2 0)) (corePlacement (.Y2 1)) (corePlacement (.Y2 2)) :=
  coreOrient_pos (by decide)

/-- Outer boundary vertices `Y2 c` are not in `coreIntVerts`. -/
lemma not_mem_coreIntVerts_Y2 (c : Fin 3) : CoreVertex.Y2 c ∉ coreIntVerts := by
  fin_cases c <;> decide

/-- The first three triangles of `coreTris` are the three tube base triangles. -/
lemma coreTris_eq_cons3 :
    coreTris =
      (.R1 1, .R0 0, .Y0 0) :: (.R1 2, .R0 1, .Y0 1) :: (.R1 0, .R0 2, .Y0 2) ::
        coreTris.drop 3 := by rfl

/-- Every non-`Y2` core vertex belongs to `coreIntVerts`. -/
lemma mem_coreIntVerts_of_ne_Y2 {v : CoreVertex} (hv : ∀ c, v ≠ .Y2 c) : v ∈ coreIntVerts := by
  cases v with
  | R0 c | R1 c | Y0 c | Y1 c => fin_cases c <;> decide
  | Y2 c => exact (hv c rfl).elim

end Papers.arxiv_2606_10152
