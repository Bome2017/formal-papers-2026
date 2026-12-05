module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zinchenko, "Two Types of Cards in
   Kelly-Ulam Conjecture", arXiv:2611.13728 (v1), https://arxiv.org/abs/2611.13728v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13728.Extensions

import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: Main Identities

This module formalizes Section 5 (Main identities) of Max Zinchenko, *Two Types of Cards in
Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`).

## Main declarations

* `Papers.arxiv_2611_13728.Counterexample.LowVert`, `HighVert`: subtypes of low and high
  vertices.
* `Papers.arxiv_2611_13728.Counterexample.S0`, `R0`, `R1`, `S1`: neighbor-change sets of
  `ce.alt u`.
* `Papers.arxiv_2611_13728.Counterexample.R0Mat`, `R1Mat`, `D0Mat`, `D1Mat`, `D2Mat`, `D3Mat`,
  `E0Mat`, `E1Mat`: `0/1` block matrices over `ℚ`.
* `Papers.arxiv_2611_13728.Counterexample.D0Mat_add_D1Mat_add_D2Mat_add_D3Mat`: Remark
  `D₀ + D₁ + D₂ + D₃ = J`.
* `Papers.arxiv_2611_13728.Counterexample.lemma5_1_a_R0`, `lemma5_1_a_R1`, `lemma5_1_b_mat`,
  `gamma`, `delta`, `p_mul_k0_eq_q_mul_gamma`, `q_mul_k1_eq_p_mul_delta`, `gamma_mul_delta`:
  Lemma 5.1(a)–(c).
* `Papers.arxiv_2611_13728.Counterexample.lemma5_2`: Lemma 5.2 (`k₁ - k₀ = θ`).
* `Papers.arxiv_2611_13728.Counterexample.prop5_3_a`, `prop5_3_b`: Proposition 5.3(a)–(b).

## Source correspondence

* Section 5 (`Ulam_s_conjecture________________.tex:734-946`): Eq. `(**)`, `S0`, `R0`, `R1`,
  `S1`, `R0Mat`–`E1Mat`, Remark `D₀ + D₁ + D₂ + D₃ = J`, Lemma `l5.1`, Lemma `l5.2`,
  Proposition `p5.3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph Matrix

section Section5

namespace Counterexample

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

private lemma mem_lowFinset_iff (ce : Counterexample G H) (x : V) :
    x ∈ ce.lowFinset ↔ G.degree x = ce.d := by
  rw [show ce.lowFinset = Finset.univ.filter fun v => G.degree v = ce.d from rfl]; simp

private lemma mem_highFinset_iff (ce : Counterexample G H) (x : V) :
    x ∈ ce.highFinset ↔ G.degree x = ce.d + 1 := by
  rw [show ce.highFinset = Finset.univ.filter fun v => G.degree v = ce.d + 1 from rfl]; simp

/-- Subtype of low vertices (`G.degree v = ce.d`). -/
abbrev LowVert (ce : Counterexample G H) := {v : V // G.degree v = ce.d}

/-- Subtype of high vertices (`G.degree w = ce.d + 1`). -/
abbrev HighVert (ce : Counterexample G H) := {w : V // G.degree w = ce.d + 1}

theorem card_lowVert (ce : Counterexample G H) : Fintype.card ce.LowVert = ce.p := by
  rw [show ce.p = ce.lowFinset.card from rfl, Fintype.card_subtype]; rfl

theorem card_highVert (ce : Counterexample G H) : Fintype.card ce.HighVert = ce.q := by
  rw [show ce.q = ce.highFinset.card from rfl, Fintype.card_subtype]; rfl

theorem lowVert_ne_highVert (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert) :
    v.1 ≠ w.1 := by
  intro h; have hv := v.2; have hw := w.2; rw [h] at hv; omega

/-- Set `S₀(v) = {x : z_v(x) = 1}` for `v ∈ L`. -/
noncomputable def S0 (ce : Counterexample G H) (v : V) : Finset V :=
  lostNeighbors G (ce.alt v) v

/-- Set `R₀(v) = {x : z_v(x) = -1}` for `v ∈ L`. -/
noncomputable def R0 (ce : Counterexample G H) (v : V) : Finset V :=
  gainedNeighbors G (ce.alt v) v

/-- Set `R₁(w) = {x : z_w(x) = 1}` for `w ∈ U`. -/
noncomputable def R1 (ce : Counterexample G H) (w : V) : Finset V :=
  lostNeighbors G (ce.alt w) w

/-- Set `S₁(w) = {x : z_w(x) = -1}` for `w ∈ U`. -/
noncomputable def S1 (ce : Counterexample G H) (w : V) : Finset V :=
  gainedNeighbors G (ce.alt w) w

theorem S0_def (ce : Counterexample G H) (v : V) :
    ce.S0 v = lostNeighbors G (ce.alt v) v := rfl

theorem R0_def (ce : Counterexample G H) (v : V) :
    ce.R0 v = gainedNeighbors G (ce.alt v) v := rfl

theorem R1_def (ce : Counterexample G H) (w : V) :
    ce.R1 w = lostNeighbors G (ce.alt w) w := rfl

theorem S1_def (ce : Counterexample G H) (w : V) :
    ce.S1 w = gainedNeighbors G (ce.alt w) w := rfl

@[simp, grind =] theorem mem_S0 (ce : Counterexample G H) (v x : V) :
    x ∈ ce.S0 v ↔ G.Adj v x ∧ ¬ (ce.alt v).Adj v x :=
  mem_lostNeighbors G (ce.alt v) v x

@[simp, grind =] theorem mem_R0 (ce : Counterexample G H) (v x : V) :
    x ∈ ce.R0 v ↔ ¬ G.Adj v x ∧ (ce.alt v).Adj v x :=
  mem_gainedNeighbors G (ce.alt v) v x

@[simp, grind =] theorem mem_R1 (ce : Counterexample G H) (w x : V) :
    x ∈ ce.R1 w ↔ G.Adj w x ∧ ¬ (ce.alt w).Adj w x :=
  mem_lostNeighbors G (ce.alt w) w x

@[simp, grind =] theorem mem_S1 (ce : Counterexample G H) (w x : V) :
    x ∈ ce.S1 w ↔ ¬ G.Adj w x ∧ (ce.alt w).Adj w x :=
  mem_gainedNeighbors G (ce.alt w) w x

theorem mem_S0_iff_zVec (ce : Counterexample G H) (v x : V) [DecidableRel (ce.alt v).Adj] :
    x ∈ ce.S0 v ↔ zVec G (ce.alt v) v x = 1 := by
  rw [mem_S0, zVec_eq_one_iff]

theorem mem_R0_iff_zVec (ce : Counterexample G H) (v x : V) [DecidableRel (ce.alt v).Adj] :
    x ∈ ce.R0 v ↔ zVec G (ce.alt v) v x = -1 := by
  rw [mem_R0, zVec_eq_neg_one_iff]

theorem mem_R1_iff_zVec (ce : Counterexample G H) (w x : V) [DecidableRel (ce.alt w).Adj] :
    x ∈ ce.R1 w ↔ zVec G (ce.alt w) w x = 1 := by
  rw [mem_R1, zVec_eq_one_iff]

theorem mem_S1_iff_zVec (ce : Counterexample G H) (w x : V) [DecidableRel (ce.alt w).Adj] :
    x ∈ ce.S1 w ↔ zVec G (ce.alt w) w x = -1 := by
  rw [mem_S1, zVec_eq_neg_one_iff]

theorem S0_subset_neighbor_high [DecidableEq V] (ce : Counterexample G H) (v : V) :
    ce.S0 v ⊆ G.neighborFinset v ∩ ce.highFinset :=
  lostNeighbors_subset ce (ce.alt_mem v)

theorem R0_subset_low_nonneighbor [DecidableEq V] (ce : Counterexample G H) (v : V) :
    ce.R0 v ⊆ ce.lowFinset \ insert v (G.neighborFinset v) :=
  gainedNeighbors_subset ce (ce.alt_mem v)

theorem R1_subset_neighbor_high [DecidableEq V] (ce : Counterexample G H) (w : V) :
    ce.R1 w ⊆ G.neighborFinset w ∩ ce.highFinset :=
  lostNeighbors_subset ce (ce.alt_mem w)

theorem S1_subset_low_nonneighbor [DecidableEq V] (ce : Counterexample G H) (w : V) :
    ce.S1 w ⊆ ce.lowFinset \ G.neighborFinset w := by
  intro x hx
  have h := Finset.mem_sdiff.mp (gainedNeighbors_subset ce (ce.alt_mem w) hx)
  exact Finset.mem_sdiff.mpr ⟨h.1, fun hnx => h.2 (Finset.mem_insert_of_mem hnx)⟩

theorem mem_S0_adj (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.S0 v) : G.Adj v x :=
  ((ce.mem_S0 v x).mp hx).1

theorem mem_S0_high (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.S0 v) :
    G.degree x = ce.d + 1 := by
  classical
  exact (ce.mem_highFinset_iff x).mp (Finset.mem_inter.mp (ce.S0_subset_neighbor_high v hx)).2

theorem mem_S0_ne (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.S0 v) : x ≠ v :=
  (G.ne_of_adj (ce.mem_S0_adj hx)).symm

theorem mem_R0_low (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.R0 v) :
    G.degree x = ce.d := by
  classical
  exact (ce.mem_lowFinset_iff x).mp (Finset.mem_sdiff.mp (ce.R0_subset_low_nonneighbor v hx)).1

theorem mem_R0_not_adj (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.R0 v) : ¬ G.Adj v x :=
  ((ce.mem_R0 v x).mp hx).1

theorem mem_R0_ne (ce : Counterexample G H) {v x : V} (hx : x ∈ ce.R0 v) : x ≠ v := by
  classical
  have hmem := Finset.mem_sdiff.mp (ce.R0_subset_low_nonneighbor v hx)
  intro heq; subst heq; exact hmem.2 (Finset.mem_insert_self _ _)

theorem mem_R1_adj (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.R1 w) : G.Adj w x :=
  ((ce.mem_R1 w x).mp hx).1

theorem mem_R1_high (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.R1 w) :
    G.degree x = ce.d + 1 := by
  classical
  exact (ce.mem_highFinset_iff x).mp (Finset.mem_inter.mp (ce.R1_subset_neighbor_high w hx)).2

theorem mem_R1_ne (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.R1 w) : x ≠ w :=
  (G.ne_of_adj (ce.mem_R1_adj hx)).symm

theorem mem_S1_low (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.S1 w) :
    G.degree x = ce.d := by
  classical
  exact (ce.mem_lowFinset_iff x).mp (Finset.mem_sdiff.mp (ce.S1_subset_low_nonneighbor w hx)).1

theorem mem_S1_not_adj (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.S1 w) : ¬ G.Adj w x :=
  ((ce.mem_S1 w x).mp hx).1

theorem mem_S1_ne (ce : Counterexample G H) {w x : V} (hx : x ∈ ce.S1 w) : x ≠ w := by
  intro heq; subst heq
  exact (ce.alt x).loopless.irrefl _ ((ce.mem_S1 x x).mp hx).2

theorem S0_card (ce : Counterexample G H) {v : V} (hv : G.degree v = ce.d) :
    (ce.S0 v).card = ce.k0 := by
  rw [S0, lostNeighbors_card ce (ce.alt_mem v) (ce.alt_ne v), ce.kappa_eq_k0 hv]

theorem R0_card (ce : Counterexample G H) {v : V} (hv : G.degree v = ce.d) :
    (ce.R0 v).card = ce.k0 := by
  rw [R0, gainedNeighbors_card ce (ce.alt_mem v) (ce.alt_ne v), ce.kappa_eq_k0 hv]

theorem R1_card (ce : Counterexample G H) {w : V} (hw : G.degree w = ce.d + 1) :
    (ce.R1 w).card = ce.k1 := by
  rw [R1, lostNeighbors_card ce (ce.alt_mem w) (ce.alt_ne w), ce.kappa_eq_k1 hw]

theorem S1_card (ce : Counterexample G H) {w : V} (hw : G.degree w = ce.d + 1) :
    (ce.S1 w).card = ce.k1 := by
  rw [S1, gainedNeighbors_card ce (ce.alt_mem w) (ce.alt_ne w), ce.kappa_eq_k1 hw]

theorem zVec_alt_eq_ite [DecidableEq V] (ce : Counterexample G H) (u x : V)
    [DecidableRel (ce.alt u).Adj] :
    zVec G (ce.alt u) u x =
      (if x ∈ ce.S0 u then (1 : ℚ) else 0) - (if x ∈ ce.R0 u then (1 : ℚ) else 0) := by
  rcases zVec_values G (ce.alt u) u x with h | h | h
  · have hs : x ∈ ce.S0 u := (ce.mem_S0_iff_zVec u x).mpr h
    have hr : x ∉ ce.R0 u := fun hc => by
      have := (ce.mem_R0_iff_zVec u x).mp hc; linarith
    rw [h]; simp only [hs, hr, ↓reduceIte, sub_zero]
  · have hs : x ∉ ce.S0 u := fun hc => by
      have := (ce.mem_S0_iff_zVec u x).mp hc; linarith
    have hr : x ∉ ce.R0 u := fun hc => by
      have := (ce.mem_R0_iff_zVec u x).mp hc; linarith
    rw [h]; simp only [hs, hr, ↓reduceIte, sub_zero]
  · have hs : x ∉ ce.S0 u := fun hc => by
      have := (ce.mem_S0_iff_zVec u x).mp hc; linarith
    have hr : x ∈ ce.R0 u := (ce.mem_R0_iff_zVec u x).mpr h
    rw [h]; simp only [hs, hr, ↓reduceIte]; norm_num

theorem zVec_alt_eq_of_high [DecidableEq V] (ce : Counterexample G H) (u : V)
    [DecidableRel (ce.alt u).Adj] {x : V} (hx : G.degree x = ce.d + 1) :
    zVec G (ce.alt u) u x = if x ∈ ce.S0 u then 1 else 0 := by
  have hnr : x ∉ ce.R0 u := fun hc => by have := ce.mem_R0_low hc; omega
  rw [ce.zVec_alt_eq_ite u x]; simp only [hnr, ↓reduceIte, sub_zero]

theorem zVec_alt_eq_of_low [DecidableEq V] (ce : Counterexample G H) (u : V)
    [DecidableRel (ce.alt u).Adj] {x : V} (hx : G.degree x = ce.d) :
    zVec G (ce.alt u) u x = if x ∈ ce.R0 u then -1 else 0 := by
  have hns : x ∉ ce.S0 u := fun hc => by have := ce.mem_S0_high hc; omega
  rw [ce.zVec_alt_eq_ite u x]; simp only [hns, ↓reduceIte]
  split_ifs <;> norm_num

theorem zVec_alt_high_eq_ite [DecidableEq V] (ce : Counterexample G H) (w : V)
    [DecidableRel (ce.alt w).Adj] {x : V} (hx : G.degree x = ce.d + 1) :
    zVec G (ce.alt w) w x = if x ∈ ce.R1 w then 1 else 0 :=
  ce.zVec_alt_eq_of_high w hx

theorem zVec_alt_low_eq_ite [DecidableEq V] (ce : Counterexample G H) (w : V)
    [DecidableRel (ce.alt w).Adj] {x : V} (hx : G.degree x = ce.d) :
    zVec G (ce.alt w) w x = if x ∈ ce.S1 w then -1 else 0 :=
  ce.zVec_alt_eq_of_low w hx

theorem zVec_alt_nonneg_of_high (ce : Counterexample G H) (u : V) [DecidableRel (ce.alt u).Adj]
    {x : V} (hx : G.degree x = ce.d + 1) : 0 ≤ zVec G (ce.alt u) u x := by
  classical
  rw [ce.zVec_alt_eq_of_high u hx]; split_ifs <;> norm_num

theorem zVec_alt_nonpos_of_low (ce : Counterexample G H) (u : V) [DecidableRel (ce.alt u).Adj]
    {x : V} (hx : G.degree x = ce.d) : zVec G (ce.alt u) u x ≤ 0 := by
  classical
  rw [ce.zVec_alt_eq_of_low u hx]; split_ifs <;> norm_num

/-- Low-vertex eigenvector identity: `(A_G - θ I) z_v = k₀ ε_v`. -/
theorem eq_star_star_low [DecidableEq V] (ce : Counterexample G H) {v : V}
    (hv : G.degree v = ce.d) :
    (G.adjMatrix ℚ - (ce.theta : ℚ) • (1 : Matrix V V ℚ)) *ᵥ zVec G (ce.alt v) v =
      (ce.k0 : ℚ) • Pi.single v (1 : ℚ) := by
  have h := adjMatrix_mulVec_zVec_extension ce (ce.alt_mem v) (ce.alt_ne v)
  rwa [chiVec_eq_zero_of_degree G hv, sub_zero, ce.kappa_eq_k0 hv] at h

/-- High-vertex eigenvector identity: `(A_G - (θ - 1) I) z_w = k₁ ε_w`. -/
theorem eq_star_star_high [DecidableEq V] (ce : Counterexample G H) {w : V}
    (hw : G.degree w = ce.d + 1) :
    (G.adjMatrix ℚ - ((ce.theta : ℚ) - 1) • (1 : Matrix V V ℚ)) *ᵥ zVec G (ce.alt w) w =
      (ce.k1 : ℚ) • Pi.single w (1 : ℚ) := by
  have h := adjMatrix_mulVec_zVec_extension ce (ce.alt_mem w) (ce.alt_ne w)
  rwa [chiVec_eq_one_of_degree G hw, ce.kappa_eq_k1 hw] at h

theorem adjMatrix_mulVec_zVec_low_apply (ce : Counterexample G H) {v : V}
    (hv : G.degree v = ce.d) {x : V} (hx : x ≠ v) :
    (G.adjMatrix ℚ *ᵥ zVec G (ce.alt v) v) x = (ce.theta : ℚ) * zVec G (ce.alt v) v x := by
  classical
  have h := congrFun (ce.eq_star_star_low hv) x
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hx, mul_zero] at h
  linarith

theorem adjMatrix_mulVec_zVec_high_apply (ce : Counterexample G H) {w : V}
    (hw : G.degree w = ce.d + 1) {x : V} (hx : x ≠ w) :
    (G.adjMatrix ℚ *ᵥ zVec G (ce.alt w) w) x =
      ((ce.theta : ℚ) - 1) * zVec G (ce.alt w) w x := by
  classical
  have h := congrFun (ce.eq_star_star_high hw) x
  rw [sub_mulVec, smul_mulVec, one_mulVec] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hx, mul_zero] at h
  linarith

private lemma sum_lowVert_eq (ce : Counterexample G H) {α : Type*} [AddCommMonoid α]
    (f : V → α) : ∑ v : ce.LowVert, f v.1 = ∑ v ∈ ce.lowFinset, f v := by
  have heq : ∑ v : ce.LowVert, f v.1 = ∑ v : ce.lowFinset, f v.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) (fun x =>
      (ce.mem_lowFinset_iff x).symm)) _ _ fun _ => rfl
  rw [heq, Finset.sum_coe_sort ce.lowFinset f]

private lemma sum_highVert_eq (ce : Counterexample G H) {α : Type*} [AddCommMonoid α]
    (f : V → α) : ∑ w : ce.HighVert, f w.1 = ∑ w ∈ ce.highFinset, f w := by
  have heq : ∑ w : ce.HighVert, f w.1 = ∑ w : ce.highFinset, f w.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) (fun x =>
      (ce.mem_highFinset_iff x).symm)) _ _ fun _ => rfl
  rw [heq, Finset.sum_coe_sort ce.highFinset f]

private lemma sum_lowVert_eq_univ (ce : Counterexample G H) {α : Type*} [AddCommMonoid α]
    (f : V → α) (hf : ∀ x : V, G.degree x ≠ ce.d → f x = 0) :
    ∑ v : ce.LowVert, f v.1 = ∑ x : V, f x := by
  rw [ce.sum_lowVert_eq f]
  exact Finset.sum_subset (Finset.subset_univ ce.lowFinset) fun x _ hx =>
    hf x fun h => hx ((ce.mem_lowFinset_iff x).mpr h)

private lemma sum_highVert_eq_univ (ce : Counterexample G H) {α : Type*} [AddCommMonoid α]
    (f : V → α) (hf : ∀ x : V, G.degree x ≠ ce.d + 1 → f x = 0) :
    ∑ w : ce.HighVert, f w.1 = ∑ x : V, f x := by
  rw [ce.sum_highVert_eq f]
  exact Finset.sum_subset (Finset.subset_univ ce.highFinset) fun x _ hx =>
    hf x fun h => hx ((ce.mem_highFinset_iff x).mpr h)

/-- Symmetry of `R₀`: `v' ∈ R₀(v) ↔ v ∈ R₀(v')` for `v, v' ∈ L`. -/
theorem lemma5_1_a_R0 (ce : Counterexample G H) {v v' : V} (hv : G.degree v = ce.d)
    (hv' : G.degree v' = ce.d) : v' ∈ ce.R0 v ↔ v ∈ ce.R0 v' := by
  rw [ce.mem_R0_iff_zVec v v', ce.mem_R0_iff_zVec v' v,
    lemma4_1_b ce (hv.trans hv'.symm) (ce.alt_mem v) (ce.alt_mem v')
      (ce.alt_ne v) (ce.alt_ne v')]

/-- Symmetry of `R₁`: `w' ∈ R₁(w) ↔ w ∈ R₁(w')` for `w, w' ∈ U`. -/
theorem lemma5_1_a_R1 (ce : Counterexample G H) {w w' : V} (hw : G.degree w = ce.d + 1)
    (hw' : G.degree w' = ce.d + 1) : w' ∈ ce.R1 w ↔ w ∈ ce.R1 w' := by
  rw [ce.mem_R1_iff_zVec w w', ce.mem_R1_iff_zVec w' w,
    lemma4_1_b ce (hw.trans hw'.symm) (ce.alt_mem w) (ce.alt_mem w')
      (ce.alt_ne w) (ce.alt_ne w')]

/-- Pointwise nonnegativity: `z_v(x) * z_w(x) ≥ 0` for all `x`. -/
theorem lemma5_1_b_prod_nonneg (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert)
    (x : V) : 0 ≤ zVec G (ce.alt v.1) v.1 x * zVec G (ce.alt w.1) w.1 x := by
  rcases ce.degree_dichotomy x with hx | hx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (ce.zVec_alt_nonpos_of_low v.1 hx) (ce.zVec_alt_nonpos_of_low w.1 hx)
  · exact mul_nonneg
      (ce.zVec_alt_nonneg_of_high v.1 hx) (ce.zVec_alt_nonneg_of_high w.1 hx)

private lemma mem_S0_aut_iff (ce : Counterexample G H) (π : G ≃g G) (v w : V) :
    w ∈ ce.S0 v ↔ π w ∈ ce.S0 (π v) := by
  rw [ce.mem_S0_iff_zVec v w, ce.mem_S0_iff_zVec (π v) (π w), ce.zVec_alt_map π v w]

private lemma mem_S1_aut_iff (ce : Counterexample G H) (π : G ≃g G) (v w : V) :
    v ∈ ce.S1 w ↔ π v ∈ ce.S1 (π w) := by
  rw [ce.mem_S1_iff_zVec w v, ce.mem_S1_iff_zVec (π w) (π v), ce.zVec_alt_map π w v]

private lemma aut_preserves_degree (π : G ≃g G) (u : V) : G.degree (π u) = G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun y _ => π.symm y)
    (fun y hy => by
      rw [mem_neighborFinset] at hy ⊢
      exact (π.map_rel_iff (a := u) (b := π.symm y)).mp (by simpa using hy))
    (fun a _ b _ hab => π.symm.injective hab)
    (fun y hy => ⟨π y, by
      rw [mem_neighborFinset] at hy ⊢
      exact π.map_rel_iff.mpr hy, π.symm_apply_apply y⟩)

section MatrixSection

variable [DecidableEq V]

/-- `0/1` matrix `R₀` indexed by `L × L`: `R₀(v, v') = [v' ∈ R₀(v)]`. -/
noncomputable def R0Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.LowVert ℚ :=
  Matrix.of fun v v' => if v'.1 ∈ ce.R0 v.1 then 1 else 0

/-- `0/1` matrix `R₁` indexed by `U × U`: `R₁(w, w') = [w' ∈ R₁(w)]`. -/
noncomputable def R1Mat (ce : Counterexample G H) : Matrix ce.HighVert ce.HighVert ℚ :=
  Matrix.of fun w w' => if w'.1 ∈ ce.R1 w.1 then 1 else 0

/-- `0/1` matrix `D₀` indexed by `L × U`: `D₀(v, w) = [w ∈ S₀(v)]`. -/
noncomputable def D0Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.HighVert ℚ :=
  Matrix.of fun v w => if w.1 ∈ ce.S0 v.1 then 1 else 0

/-- `0/1` matrix `D₁` indexed by `L × U`: `D₁(v, w) = [v ∈ S₁(w)]`. -/
noncomputable def D1Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.HighVert ℚ :=
  Matrix.of fun v w => if v.1 ∈ ce.S1 w.1 then 1 else 0

/-- `0/1` matrix `D₂` indexed by `L × U`: `D₂(v, w) = [v ~ w ∧ w ∉ S₀(v)]`. -/
noncomputable def D2Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.HighVert ℚ :=
  Matrix.of fun v w => if G.Adj v.1 w.1 ∧ w.1 ∉ ce.S0 v.1 then 1 else 0

/-- `0/1` matrix `D₃` indexed by `L × U`: `D₃(v, w) = [v ≁ w ∧ v ∉ S₁(w)]`. -/
noncomputable def D3Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.HighVert ℚ :=
  Matrix.of fun v w => if ¬ G.Adj v.1 w.1 ∧ v.1 ∉ ce.S1 w.1 then 1 else 0

/-- `0/1` matrix `E₀` indexed by `L × L`: `E₀(v, v') = [v' ≠ v ∧ v' ≁ v ∧ v' ∉ R₀(v)]`. -/
noncomputable def E0Mat (ce : Counterexample G H) : Matrix ce.LowVert ce.LowVert ℚ :=
  Matrix.of fun v v' => if v'.1 ≠ v.1 ∧ ¬ G.Adj v.1 v'.1 ∧ v'.1 ∉ ce.R0 v.1 then 1 else 0

/-- `0/1` matrix `E₁` indexed by `U × U`: `E₁(w, w') = [w' ~ w ∧ w' ∉ R₁(w)]`. -/
noncomputable def E1Mat (ce : Counterexample G H) : Matrix ce.HighVert ce.HighVert ℚ :=
  Matrix.of fun w w' => if G.Adj w.1 w'.1 ∧ w'.1 ∉ ce.R1 w.1 then 1 else 0

@[simp, grind =] theorem R0Mat_apply (ce : Counterexample G H) (v v' : ce.LowVert) :
    ce.R0Mat v v' = if v'.1 ∈ ce.R0 v.1 then 1 else 0 := rfl

@[simp, grind =] theorem R1Mat_apply (ce : Counterexample G H) (w w' : ce.HighVert) :
    ce.R1Mat w w' = if w'.1 ∈ ce.R1 w.1 then 1 else 0 := rfl

@[simp, grind =] theorem D0Mat_apply (ce : Counterexample G H) (v : ce.LowVert)
    (w : ce.HighVert) :
    ce.D0Mat v w = if w.1 ∈ ce.S0 v.1 then 1 else 0 := rfl

@[simp, grind =] theorem D1Mat_apply (ce : Counterexample G H) (v : ce.LowVert)
    (w : ce.HighVert) :
    ce.D1Mat v w = if v.1 ∈ ce.S1 w.1 then 1 else 0 := rfl

@[simp, grind =] theorem D2Mat_apply (ce : Counterexample G H) (v : ce.LowVert)
    (w : ce.HighVert) :
    ce.D2Mat v w = if G.Adj v.1 w.1 ∧ w.1 ∉ ce.S0 v.1 then 1 else 0 := rfl

@[simp, grind =] theorem D3Mat_apply (ce : Counterexample G H) (v : ce.LowVert)
    (w : ce.HighVert) :
    ce.D3Mat v w = if ¬ G.Adj v.1 w.1 ∧ v.1 ∉ ce.S1 w.1 then 1 else 0 := rfl

@[simp, grind =] theorem E0Mat_apply (ce : Counterexample G H) (v v' : ce.LowVert) :
    ce.E0Mat v v' = if v'.1 ≠ v.1 ∧ ¬ G.Adj v.1 v'.1 ∧ v'.1 ∉ ce.R0 v.1 then 1 else 0 := rfl

@[simp, grind =] theorem E1Mat_apply (ce : Counterexample G H) (w w' : ce.HighVert) :
    ce.E1Mat w w' = if G.Adj w.1 w'.1 ∧ w'.1 ∉ ce.R1 w.1 then 1 else 0 := rfl

/-- The four `L × U` indicator matrices sum to the all-ones `p × q` matrix:
`D₀ + D₁ + D₂ + D₃ = J`. -/
theorem D0Mat_add_D1Mat_add_D2Mat_add_D3Mat (ce : Counterexample G H) :
    ce.D0Mat + ce.D1Mat + ce.D2Mat + ce.D3Mat = Matrix.of (fun _ _ => (1 : ℚ)) := by
  ext v w
  simp only [Matrix.add_apply, D0Mat_apply, D1Mat_apply, D2Mat_apply, D3Mat_apply,
    Matrix.of_apply]
  by_cases hadj : G.Adj v.1 w.1
  · have hns1 : v.1 ∉ ce.S1 w.1 := fun h => ce.mem_S1_not_adj h hadj.symm
    by_cases hs0 : w.1 ∈ ce.S0 v.1 <;> simp [hadj, hns1, hs0]
  · have hns0 : w.1 ∉ ce.S0 v.1 := fun h => hadj (ce.mem_S0_adj h)
    by_cases hs1 : v.1 ∈ ce.S1 w.1 <;> simp [hadj, hns0, hs1]

theorem D2Mat_add_D3Mat_apply (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert) :
    (ce.D2Mat + ce.D3Mat) v w = 1 - ce.D0Mat v w - ce.D1Mat v w := by
  have h := congrFun (congrFun ce.D0Mat_add_D1Mat_add_D2Mat_add_D3Mat v) w
  simp only [Matrix.add_apply, Matrix.of_apply] at h
  rw [Matrix.add_apply]; linarith

private lemma sum_ite_mem_eq_card (S : Finset V) :
    (∑ x : V, if x ∈ S then (1 : ℚ) else 0) = (S.card : ℚ) := by simp

theorem R0Mat_transpose (ce : Counterexample G H) : ce.R0Matᵀ = ce.R0Mat := by
  ext v v'
  simp only [Matrix.transpose_apply, R0Mat_apply]
  have h := ce.lemma5_1_a_R0 v'.2 v.2
  by_cases h1 : v.1 ∈ ce.R0 v'.1
  · simp [h1, h.mp h1]
  · simp [h1, show v'.1 ∉ ce.R0 v.1 from fun hc => h1 (h.mpr hc)]

theorem R1Mat_transpose (ce : Counterexample G H) : ce.R1Matᵀ = ce.R1Mat := by
  ext w w'
  simp only [Matrix.transpose_apply, R1Mat_apply]
  have h := ce.lemma5_1_a_R1 w'.2 w.2
  by_cases h1 : w.1 ∈ ce.R1 w'.1
  · simp [h1, h.mp h1]
  · simp [h1, show w'.1 ∉ ce.R1 w.1 from fun hc => h1 (h.mpr hc)]

private lemma zVec_dot_eq_sum_inter (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert) :
    (∑ x : V, if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then (1 : ℚ) else 0) +
      (∑ x : V, if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then (1 : ℚ) else 0) =
      zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 := by
  rw [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases ce.degree_dichotomy x with hx | hx
  · have hns0 : x ∉ ce.S0 v.1 := fun hc => by have := ce.mem_S0_high hc; omega
    have hnr1 : x ∉ ce.R1 w.1 := fun hc => by have := ce.mem_R1_high hc; omega
    rw [ce.zVec_alt_eq_of_low v.1 hx, ce.zVec_alt_low_eq_ite w.1 hx]
    by_cases hr0 : x ∈ ce.R0 v.1 <;> by_cases hs1 : x ∈ ce.S1 w.1 <;>
      simp [hns0, hnr1, hr0, hs1]
  · have hnr0 : x ∉ ce.R0 v.1 := fun hc => by have := ce.mem_R0_low hc; omega
    have hns1 : x ∉ ce.S1 w.1 := fun hc => by have := ce.mem_S1_low hc; omega
    rw [ce.zVec_alt_eq_of_high v.1 hx, ce.zVec_alt_high_eq_ite w.1 hx]
    by_cases hs0 : x ∈ ce.S0 v.1 <;> by_cases hr1 : x ∈ ce.R1 w.1 <;>
      simp [hnr0, hns1, hs0, hr1]

/-- Inner product identity for `z_v` and `z_w`:
`|S₀(v) ∩ R₁(w)| + |R₀(v) ∩ S₁(w)| = ⟨z_v, z_w⟩ = k₁[w ∈ S₀(v)] + k₀[v ∈ S₁(w)]`. -/
theorem lemma5_1_b_dot (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert) :
    ((ce.S0 v.1 ∩ ce.R1 w.1).card : ℚ) + ((ce.R0 v.1 ∩ ce.S1 w.1).card : ℚ) =
      zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 ∧
    zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 =
      (ce.k1 : ℚ) * (if w.1 ∈ ce.S0 v.1 then 1 else 0) +
        (ce.k0 : ℚ) * (if v.1 ∈ ce.S1 w.1 then 1 else 0) := by
  have h1 : ((ce.S0 v.1 ∩ ce.R1 w.1).card : ℚ) + ((ce.R0 v.1 ∩ ce.S1 w.1).card : ℚ) =
      zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 := by
    have hcard (S : Finset V) : (S.card : ℚ) = ∑ x : V, if x ∈ S then (1 : ℚ) else 0 := by
      simp
    rw [hcard, hcard]
    convert ce.zVec_dot_eq_sum_inter v w using 2 <;> simp [Finset.mem_inter]
  have h2 : zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 =
      (ce.k1 : ℚ) * (if w.1 ∈ ce.S0 v.1 then 1 else 0) +
        (ce.k0 : ℚ) * (if v.1 ∈ ce.S1 w.1 then 1 else 0) := by
    have h41 := lemma4_1_a ce v.2 w.2 (ce.alt_mem v.1) (ce.alt_mem w.1)
      (ce.alt_ne v.1) (ce.alt_ne w.1)
    rw [ce.zVec_alt_eq_of_high v.1 w.2, ce.zVec_alt_low_eq_ite w.1 v.2] at h41
    rw [h41]
    by_cases hs0 : w.1 ∈ ce.S0 v.1 <;> by_cases hs1 : v.1 ∈ ce.S1 w.1 <;> simp [hs0, hs1]
  exact ⟨h1, h2⟩

theorem lemma5_1_b_dot_eq (ce : Counterexample G H) (v : ce.LowVert) (w : ce.HighVert) :
    zVec G (ce.alt v.1) v.1 ⬝ᵥ zVec G (ce.alt w.1) w.1 =
      (ce.k1 : ℚ) * ce.D0Mat v w + (ce.k0 : ℚ) * ce.D1Mat v w := by
  simpa [D0Mat_apply, D1Mat_apply] using (ce.lemma5_1_b_dot v w).2

/-- Matrix identity `R₀ D₁ + D₀ R₁ = k₁ D₀ + k₀ D₁`. -/
theorem lemma5_1_b_mat (ce : Counterexample G H) :
    ce.R0Mat * ce.D1Mat + ce.D0Mat * ce.R1Mat =
      (ce.k1 : ℚ) • ce.D0Mat + (ce.k0 : ℚ) • ce.D1Mat := by
  ext v w
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    R0Mat_apply, D1Mat_apply, D0Mat_apply, R1Mat_apply]
  have hR0D1 : ∑ v' : ce.LowVert,
      (if v'.1 ∈ ce.R0 v.1 then (1 : ℚ) else 0) * (if v'.1 ∈ ce.S1 w.1 then 1 else 0) =
      ∑ x : V, if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then (1 : ℚ) else 0 := by
    rw [← ce.sum_lowVert_eq_univ _ (fun x hx => by
      have hn : ¬ (x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1) := fun h => hx (ce.mem_R0_low h.1)
      simp only [hn, ↓reduceIte])]
    refine Finset.sum_congr rfl fun v' _ => ?_
    by_cases h1' : v'.1 ∈ ce.R0 v.1 <;> by_cases h2' : v'.1 ∈ ce.S1 w.1 <;> simp [h1', h2']
  have hD0R1 : ∑ w' : ce.HighVert,
      (if w'.1 ∈ ce.S0 v.1 then (1 : ℚ) else 0) * (if w.1 ∈ ce.R1 w'.1 then 1 else 0) =
      ∑ x : V, if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then (1 : ℚ) else 0 := by
    rw [← ce.sum_highVert_eq_univ _ (fun x hx => by
      have hn : ¬ (x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1) := fun h => hx (ce.mem_S0_high h.1)
      simp only [hn, ↓reduceIte])]
    refine Finset.sum_congr rfl fun w' _ => ?_
    have hsym := ce.lemma5_1_a_R1 w'.2 w.2
    by_cases h1' : w'.1 ∈ ce.S0 v.1 <;> by_cases h2' : w'.1 ∈ ce.R1 w.1
    · simp [h1', h2', hsym.mpr h2']
    · simp [h1', h2', show w.1 ∉ ce.R1 w'.1 from fun hc => h2' (hsym.mp hc)]
    · simp [h1']
    · simp [h1']
  rw [hR0D1, hD0R1, add_comm, ce.zVec_dot_eq_sum_inter v w]
  simpa [D0Mat_apply, D1Mat_apply] using ce.lemma5_1_b_dot_eq v w

/-- Common column sum `γ` of `D₀`: number of `v ∈ L` with `w ∈ S₀(v)`. -/
noncomputable def gamma (ce : Counterexample G H) : ℕ :=
  let w₀ := Classical.choose ce.exists_high
  (Finset.univ.filter fun v : ce.LowVert => w₀ ∈ ce.S0 v.1).card

/-- Common row sum `δ` of `D₁`: number of `w ∈ U` with `v ∈ S₁(w)`. -/
noncomputable def delta (ce : Counterexample G H) : ℕ :=
  let v₀ := Classical.choose ce.exists_low
  (Finset.univ.filter fun w : ce.HighVert => v₀ ∈ ce.S1 w.1).card

theorem D0Mat_row_sum (ce : Counterexample G H) (v : ce.LowVert) :
    ∑ w : ce.HighVert, ce.D0Mat v w = (ce.k0 : ℚ) := by
  have hsub : ∑ w : ce.HighVert, ce.D0Mat v w =
      ∑ x : V, if x ∈ ce.S0 v.1 then (1 : ℚ) else 0 := by
    rw [← ce.sum_highVert_eq_univ _ (fun x hx => by
      have hn : x ∉ ce.S0 v.1 := fun h => hx (ce.mem_S0_high h); simp [hn])]
    exact Finset.sum_congr rfl fun w _ => ce.D0Mat_apply v w
  rw [hsub, sum_ite_mem_eq_card, ce.S0_card v.2]

theorem D1Mat_col_sum (ce : Counterexample G H) (w : ce.HighVert) :
    ∑ v : ce.LowVert, ce.D1Mat v w = (ce.k1 : ℚ) := by
  have hsub : ∑ v : ce.LowVert, ce.D1Mat v w =
      ∑ x : V, if x ∈ ce.S1 w.1 then (1 : ℚ) else 0 := by
    rw [← ce.sum_lowVert_eq_univ _ (fun x hx => by
      have hn : x ∉ ce.S1 w.1 := fun h => hx (ce.mem_S1_low h); simp [hn])]
    exact Finset.sum_congr rfl fun v _ => ce.D1Mat_apply v w
  rw [hsub, sum_ite_mem_eq_card, ce.S1_card w.2]

theorem D0Mat_col_card (ce : Counterexample G H) (w : ce.HighVert) :
    (Finset.univ.filter fun v : ce.LowVert => w.1 ∈ ce.S0 v.1).card = ce.gamma := by
  let w₀ : V := Classical.choose ce.exists_high
  have hw₀ : G.degree w₀ = ce.d + 1 := Classical.choose_spec ce.exists_high
  obtain ⟨π, hπ⟩ := ce.aut_transitive_high w.2 hw₀
  change (Finset.univ.filter fun v : ce.LowVert => w.1 ∈ ce.S0 v.1).card =
    (Finset.univ.filter fun v : ce.LowVert => w₀ ∈ ce.S0 v.1).card
  refine Finset.card_bij
    (fun v _ => ⟨π v.1, (aut_preserves_degree π v.1).trans v.2⟩)
    (fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← hπ]
      exact (ce.mem_S0_aut_iff π v.1 w.1).mp hv)
    (fun a _ b _ hab => Subtype.ext (π.injective (congrArg Subtype.val hab)))
    (fun v' hv' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      refine ⟨⟨π.symm v'.1, (aut_preserves_degree π.symm v'.1).trans v'.2⟩, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ce.mem_S0_aut_iff π (π.symm v'.1) w.1).mpr (by simpa [hπ] using hv'))

theorem D1Mat_row_card (ce : Counterexample G H) (v : ce.LowVert) :
    (Finset.univ.filter fun w : ce.HighVert => v.1 ∈ ce.S1 w.1).card = ce.delta := by
  let v₀ : V := Classical.choose ce.exists_low
  have hv₀ : G.degree v₀ = ce.d := Classical.choose_spec ce.exists_low
  obtain ⟨π, hπ⟩ := ce.aut_transitive_low v.2 hv₀
  change (Finset.univ.filter fun w : ce.HighVert => v.1 ∈ ce.S1 w.1).card =
    (Finset.univ.filter fun w : ce.HighVert => v₀ ∈ ce.S1 w.1).card
  refine Finset.card_bij
    (fun w _ => ⟨π w.1, (aut_preserves_degree π w.1).trans w.2⟩)
    (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hπ]
      exact (ce.mem_S1_aut_iff π v.1 w.1).mp hw)
    (fun a _ b _ hab => Subtype.ext (π.injective (congrArg Subtype.val hab)))
    (fun w' hw' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
      refine ⟨⟨π.symm w'.1, (aut_preserves_degree π.symm w'.1).trans w'.2⟩, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ce.mem_S1_aut_iff π v.1 (π.symm w'.1)).mpr (by simpa [hπ] using hw'))

theorem D0Mat_col_sum (ce : Counterexample G H) (w : ce.HighVert) :
    ∑ v : ce.LowVert, ce.D0Mat v w = (ce.gamma : ℚ) := by
  simp only [D0Mat_apply, Finset.sum_boole, ce.D0Mat_col_card w]

theorem D1Mat_row_sum (ce : Counterexample G H) (v : ce.LowVert) :
    ∑ w : ce.HighVert, ce.D1Mat v w = (ce.delta : ℚ) := by
  simp only [D1Mat_apply, Finset.sum_boole, ce.D1Mat_row_card v]

/-- Double-counting relation `p * k₀ = q * γ` for `D₀`. -/
theorem p_mul_k0_eq_q_mul_gamma (ce : Counterexample G H) :
    ce.p * ce.k0 = ce.q * ce.gamma := by
  have h1 : (∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D0Mat v w) = ((ce.p * ce.k0 : ℕ) : ℚ) := by
    simp_rw [ce.D0Mat_row_sum, Finset.sum_const, Finset.card_univ, ce.card_lowVert, nsmul_eq_mul,
      Nat.cast_mul]
  have h2 : (∑ w : ce.HighVert, ∑ v : ce.LowVert, ce.D0Mat v w) =
      ((ce.q * ce.gamma : ℕ) : ℚ) := by
    simp_rw [ce.D0Mat_col_sum, Finset.sum_const, Finset.card_univ, ce.card_highVert, nsmul_eq_mul,
      Nat.cast_mul]
  rw [Finset.sum_comm (f := fun v w => ce.D0Mat v w)] at h1
  exact_mod_cast h1.symm.trans h2

/-- Double-counting relation `q * k₁ = p * δ` for `D₁`. -/
theorem q_mul_k1_eq_p_mul_delta (ce : Counterexample G H) :
    ce.q * ce.k1 = ce.p * ce.delta := by
  have h1 : (∑ w : ce.HighVert, ∑ v : ce.LowVert, ce.D1Mat v w) = ((ce.q * ce.k1 : ℕ) : ℚ) := by
    simp_rw [ce.D1Mat_col_sum, Finset.sum_const, Finset.card_univ, ce.card_highVert, nsmul_eq_mul,
      Nat.cast_mul]
  have h2 : (∑ v : ce.LowVert, ∑ w : ce.HighVert, ce.D1Mat v w) =
      ((ce.p * ce.delta : ℕ) : ℚ) := by
    simp_rw [ce.D1Mat_row_sum, Finset.sum_const, Finset.card_univ, ce.card_lowVert, nsmul_eq_mul,
      Nat.cast_mul]
  rw [Finset.sum_comm (f := fun w v => ce.D1Mat v w)] at h1
  exact_mod_cast h1.symm.trans h2

/-- Product relation `γ * δ = k₀ * k₁`. -/
theorem gamma_mul_delta (ce : Counterexample G H) :
    ce.gamma * ce.delta = ce.k0 * ce.k1 := by
  have hp : 0 < ce.p := ce.p_pos
  have hq : 0 < ce.q := ce.q_pos
  have h1 := ce.p_mul_k0_eq_q_mul_gamma
  have h2 := ce.q_mul_k1_eq_p_mul_delta
  have hmul : (ce.p * ce.q) * (ce.gamma * ce.delta) = (ce.p * ce.q) * (ce.k0 * ce.k1) := by
    calc (ce.p * ce.q) * (ce.gamma * ce.delta)
        = (ce.q * ce.gamma) * (ce.p * ce.delta) := by ring
      _ = (ce.p * ce.k0) * (ce.q * ce.k1) := by rw [h1, h2]
      _ = (ce.p * ce.q) * (ce.k0 * ce.k1) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq) hmul

/-- Positivity of the row sum `δ` of `D₁`: `1 ≤ δ`. -/
theorem delta_pos (ce : Counterexample G H) : 1 ≤ ce.delta := by
  have h := ce.q_mul_k1_eq_p_mul_delta
  have hpos : 0 < ce.p * ce.delta := by
    rw [← h]; exact Nat.mul_pos ce.q_pos ce.k1_pos
  exact Nat.pos_of_mul_pos_left hpos

theorem gamma_pos (ce : Counterexample G H) : 1 ≤ ce.gamma := by
  have h := ce.p_mul_k0_eq_q_mul_gamma
  have hpos : 0 < ce.q * ce.gamma := by
    rw [← h]; exact Nat.mul_pos ce.p_pos ce.k0_pos
  exact Nat.pos_of_mul_pos_left hpos

end MatrixSection

/-- Every low vertex lies in `S₁(w)` for some high vertex `w`. -/
theorem exists_mem_S1 (ce : Counterexample G H) {v : V} (hv : G.degree v = ce.d) :
    ∃ w : V, G.degree w = ce.d + 1 ∧ v ∈ ce.S1 w := by
  classical
  have hcard : 0 < (Finset.univ.filter fun w : ce.HighVert => v ∈ ce.S1 w.1).card := by
    rw [ce.D1Mat_row_card ⟨v, hv⟩]; exact ce.delta_pos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact ⟨w.1, w.2, hw⟩

private lemma alt_adj_mul_zVec_sum (ce : Counterexample G H) (u₁ u₂ : V) :
    ∑ y : V, (if (ce.alt u₁).Adj u₁ y then (1 : ℚ) else 0) * zVec G (ce.alt u₂) u₂ y =
      (G.adjMatrix ℚ *ᵥ zVec G (ce.alt u₂) u₂) u₁ -
        zVec G (ce.alt u₁) u₁ ⬝ᵥ zVec G (ce.alt u₂) u₂ := by
  have h1 : ∀ y : V, (if (ce.alt u₁).Adj u₁ y then (1 : ℚ) else 0) =
      (if G.Adj u₁ y then (1 : ℚ) else 0) - zVec G (ce.alt u₁) u₁ y := by
    intro y; simp only [zVec_apply]; ring
  simp only [h1, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    adjMatrix_mulVec_apply, dotProduct]
  congr 1
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun y : V => G.Adj u₁ y) = G.neighborFinset u₁ := by
    ext y; simp [mem_neighborFinset]
  rw [hfilt]

theorem lemma5_2_ge (ce : Counterexample G H) : (ce.k0 : ℤ) + ce.theta ≤ (ce.k1 : ℤ) := by
  classical
  obtain ⟨w, hw⟩ := ce.exists_high
  obtain ⟨v, hvS1⟩ := Finset.card_pos.mp
    (by rw [ce.S1_card hw]; exact ce.k1_pos : 0 < (ce.S1 w).card)
  have hv : G.degree v = ce.d := ce.mem_S1_low hvS1
  have hw_not_S0 : w ∉ ce.S0 v := fun h => ce.mem_S1_not_adj hvS1 (ce.mem_S0_adj h).symm
  have hdot : zVec G (ce.alt v) v ⬝ᵥ zVec G (ce.alt w) w = (ce.k0 : ℚ) := by
    have h := (ce.lemma5_1_b_dot ⟨v, hv⟩ ⟨w, hw⟩).2
    simp only [hw_not_S0, ↓reduceIte, hvS1, mul_zero, mul_one, zero_add] at h; exact h
  have hAG : (G.adjMatrix ℚ *ᵥ zVec G (ce.alt w) w) v = 1 - (ce.theta : ℚ) := by
    rw [ce.adjMatrix_mulVec_zVec_high_apply hw (ce.lowVert_ne_highVert ⟨v, hv⟩ ⟨w, hw⟩),
      (ce.mem_S1_iff_zVec w v).mp hvS1]; ring
  have hsum_exact : ∑ y : V, (if (ce.alt v).Adj v y then (1 : ℚ) else 0) *
      zVec G (ce.alt w) w y = 1 - (ce.theta : ℚ) - (ce.k0 : ℚ) := by
    rw [ce.alt_adj_mul_zVec_sum v w, hAG, hdot]
  have hterm (y : V) : (if y ∈ (ce.S1 w).erase v then (-1 : ℚ) else 0) ≤
      (if (ce.alt v).Adj v y then (1 : ℚ) else 0) * zVec G (ce.alt w) w y := by
    by_cases hyv : y = v
    · subst hyv; simp [SimpleGraph.irrefl]
    · by_cases hyS1 : y ∈ ce.S1 w
      · simp only [Finset.mem_erase.mpr ⟨hyv, hyS1⟩, ↓reduceIte, (ce.mem_S1_iff_zVec w y).mp hyS1]
        split_ifs <;> norm_num
      · simp only [show y ∉ (ce.S1 w).erase v from fun h => hyS1 (Finset.mem_of_mem_erase h),
          ↓reduceIte]
        have hzy : 0 ≤ zVec G (ce.alt w) w y := by
          rcases ce.degree_dichotomy y with hy | hy
          · rw [ce.zVec_alt_low_eq_ite w hy]; simp [hyS1]
          · exact ce.zVec_alt_nonneg_of_high w hy
        exact mul_nonneg (by split_ifs <;> norm_num) hzy
  have hsum_lb : -((ce.k1 : ℚ) - 1) ≤
      ∑ y : V, (if (ce.alt v).Adj v y then (1 : ℚ) else 0) * zVec G (ce.alt w) w y := by
    calc -((ce.k1 : ℚ) - 1)
        = -(((ce.S1 w).erase v).card : ℚ) := by
          rw [Finset.card_erase_of_mem hvS1, ce.S1_card hw, Nat.cast_sub ce.k1_pos, Nat.cast_one]
      _ = ∑ y : V, if y ∈ (ce.S1 w).erase v then (-1 : ℚ) else 0 := by
          rw [← sum_ite_mem_eq_card, ← Finset.sum_neg_distrib]; simp only [neg_ite, neg_zero]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hterm y
  exact_mod_cast (by linarith : (ce.k0 : ℚ) + (ce.theta : ℚ) ≤ (ce.k1 : ℚ))

theorem lemma5_2_le (ce : Counterexample G H) : (ce.k1 : ℤ) ≤ (ce.k0 : ℤ) + ce.theta := by
  classical
  obtain ⟨v, hv⟩ := ce.exists_low
  obtain ⟨w, hwS0⟩ := Finset.card_pos.mp
    (by rw [ce.S0_card hv]; exact ce.k0_pos : 0 < (ce.S0 v).card)
  have hw : G.degree w = ce.d + 1 := ce.mem_S0_high hwS0
  have hv_not_S1 : v ∉ ce.S1 w := fun h => ce.mem_S1_not_adj h (ce.mem_S0_adj hwS0).symm
  have hdot : zVec G (ce.alt v) v ⬝ᵥ zVec G (ce.alt w) w = (ce.k1 : ℚ) := by
    have h := (ce.lemma5_1_b_dot ⟨v, hv⟩ ⟨w, hw⟩).2
    simp only [hwS0, ↓reduceIte, hv_not_S1, mul_one, mul_zero, add_zero] at h; exact h
  have hAG : (G.adjMatrix ℚ *ᵥ zVec G (ce.alt v) v) w = (ce.theta : ℚ) := by
    rw [ce.adjMatrix_mulVec_zVec_low_apply hv (ce.lowVert_ne_highVert ⟨v, hv⟩ ⟨w, hw⟩).symm,
      (ce.mem_S0_iff_zVec v w).mp hwS0, mul_one]
  have hsum_exact : ∑ y : V, (if (ce.alt w).Adj w y then (1 : ℚ) else 0) *
      zVec G (ce.alt v) v y = (ce.theta : ℚ) - (ce.k1 : ℚ) := by
    rw [ce.alt_adj_mul_zVec_sum w v, hAG, dotProduct_comm, hdot]
  have hterm (y : V) : (if y ∈ ce.R0 v then (-1 : ℚ) else 0) ≤
      (if (ce.alt w).Adj w y then (1 : ℚ) else 0) * zVec G (ce.alt v) v y := by
    by_cases hyR0 : y ∈ ce.R0 v
    · simp only [hyR0, ↓reduceIte, (ce.mem_R0_iff_zVec v y).mp hyR0]
      split_ifs <;> norm_num
    · simp only [hyR0, ↓reduceIte]
      have hzy : 0 ≤ zVec G (ce.alt v) v y := by
        rcases ce.degree_dichotomy y with hy | hy
        · rw [ce.zVec_alt_eq_of_low v hy]; simp [hyR0]
        · exact ce.zVec_alt_nonneg_of_high v hy
      exact mul_nonneg (by split_ifs <;> norm_num) hzy
  have hsum_lb : -(ce.k0 : ℚ) ≤
      ∑ y : V, (if (ce.alt w).Adj w y then (1 : ℚ) else 0) * zVec G (ce.alt v) v y := by
    calc -(ce.k0 : ℚ) = -((ce.R0 v).card : ℚ) := by rw [ce.R0_card hv]
      _ = ∑ y : V, if y ∈ ce.R0 v then (-1 : ℚ) else 0 := by
          rw [← sum_ite_mem_eq_card, ← Finset.sum_neg_distrib]; simp only [neg_ite, neg_zero]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hterm y
  exact_mod_cast (by linarith : (ce.k1 : ℚ) ≤ (ce.k0 : ℚ) + (ce.theta : ℚ))

/-- Fundamental difference identity relating extension counts and spectral parameter:
`k₁ - k₀ = θ`. -/
theorem lemma5_2 (ce : Counterexample G H) : (ce.k1 : ℤ) - (ce.k0 : ℤ) = ce.theta := by
  have h1 := ce.lemma5_2_ge
  have h2 := ce.lemma5_2_le
  omega

theorem theta_eq_k1_sub_k0_rat (ce : Counterexample G H) :
    (ce.theta : ℚ) = (ce.k1 : ℚ) - (ce.k0 : ℚ) := by
  exact_mod_cast ce.lemma5_2.symm

section Prop53

variable [DecidableEq V]

private lemma adjMatrix_mulVec_zVec_eq_sum (ce : Counterexample G H) (u₁ u₂ : V) :
    (∑ x : V, if x ∈ ce.S0 u₁ ∧ G.Adj u₂ x then (1 : ℚ) else 0) -
      (∑ x : V, if x ∈ ce.R0 u₁ ∧ G.Adj u₂ x then (1 : ℚ) else 0) =
      (G.adjMatrix ℚ *ᵥ zVec G (ce.alt u₁) u₁) u₂ := by
  rw [← Finset.sum_sub_distrib, adjMatrix_mulVec_apply]
  have hfilt : (G.neighborFinset u₂).sum (zVec G (ce.alt u₁) u₁) =
      ∑ x : V, if G.Adj u₂ x then zVec G (ce.alt u₁) u₁ x else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext x; simp [mem_neighborFinset]
  rw [hfilt]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ce.zVec_alt_eq_ite u₁ x]
  by_cases hadj : G.Adj u₂ x <;> by_cases hs0 : x ∈ ce.S0 u₁ <;>
    by_cases hr0 : x ∈ ce.R0 u₁ <;> simp [hadj, hs0, hr0]

/-- Block matrix identity `R₀ D₃ + D₀ E₁ = k₀ (D₂ + D₃)`. -/
theorem prop5_3_a (ce : Counterexample G H) :
    ce.R0Mat * ce.D3Mat + ce.D0Mat * ce.E1Mat = (ce.k0 : ℚ) • (ce.D2Mat + ce.D3Mat) := by
  ext v w
  have hR0D3 : ∑ v' : ce.LowVert, ce.R0Mat v v' * ce.D3Mat v' w =
      (ce.k0 : ℚ) - (∑ x : V, if x ∈ ce.R0 v.1 ∧ G.Adj w.1 x then (1 : ℚ) else 0) -
        (∑ x : V, if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then (1 : ℚ) else 0) := by
    simp only [R0Mat_apply, D3Mat_apply]
    have hsum1 : ∑ v' : ce.LowVert,
        (if v'.1 ∈ ce.R0 v.1 then (1 : ℚ) else 0) *
          (if ¬ G.Adj v'.1 w.1 ∧ v'.1 ∉ ce.S1 w.1 then 1 else 0) =
        ∑ x : V, ((if x ∈ ce.R0 v.1 then (1 : ℚ) else 0) -
          (if x ∈ ce.R0 v.1 ∧ G.Adj w.1 x then 1 else 0) -
          (if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then 1 else 0)) := by
      rw [← ce.sum_lowVert_eq_univ _ (fun x hx => by
        have hn : x ∉ ce.R0 v.1 := fun h => hx (ce.mem_R0_low h); simp [hn])]
      refine Finset.sum_congr rfl fun v' _ => ?_
      by_cases hr0 : v'.1 ∈ ce.R0 v.1
      · by_cases hadj : G.Adj w.1 v'.1
        · have hns1 : v'.1 ∉ ce.S1 w.1 := fun h => ce.mem_S1_not_adj h hadj
          simp [hr0, hadj, hadj.symm, hns1]
        · by_cases hs1 : v'.1 ∈ ce.S1 w.1 <;> simp [hr0, hadj, G.adj_comm v'.1 w.1, hs1]
      · simp [hr0]
    rw [hsum1, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_ite_mem_eq_card, ce.R0_card v.2]
  have hD0E1 : ∑ w' : ce.HighVert, ce.D0Mat v w' * ce.E1Mat w' w =
      (∑ x : V, if x ∈ ce.S0 v.1 ∧ G.Adj w.1 x then (1 : ℚ) else 0) -
        (∑ x : V, if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then (1 : ℚ) else 0) := by
    simp only [D0Mat_apply, E1Mat_apply]
    have hsum1 : ∑ w' : ce.HighVert,
        (if w'.1 ∈ ce.S0 v.1 then (1 : ℚ) else 0) *
          (if G.Adj w'.1 w.1 ∧ w.1 ∉ ce.R1 w'.1 then 1 else 0) =
        ∑ x : V, ((if x ∈ ce.S0 v.1 ∧ G.Adj w.1 x then (1 : ℚ) else 0) -
          (if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then 1 else 0)) := by
      rw [← ce.sum_highVert_eq_univ _ (fun x hx => by
        have hn : x ∉ ce.S0 v.1 := fun h => hx (ce.mem_S0_high h); simp [hn])]
      refine Finset.sum_congr rfl fun w' _ => ?_
      have hsym := ce.lemma5_1_a_R1 w'.2 w.2
      by_cases hs0 : w'.1 ∈ ce.S0 v.1
      · by_cases hr1 : w'.1 ∈ ce.R1 w.1
        · have hadj : G.Adj w.1 w'.1 := ce.mem_R1_adj hr1
          simp [hs0, hr1, hsym.mpr hr1, hadj, hadj.symm]
        · have hr1' : w.1 ∉ ce.R1 w'.1 := fun hc => hr1 (hsym.mp hc)
          by_cases hadj : G.Adj w.1 w'.1 <;> simp [hs0, hr1, hr1', hadj, G.adj_comm w'.1 w.1]
      · simp [hs0]
    rw [hsum1, Finset.sum_sub_distrib]
  have hAz : (∑ x : V, if x ∈ ce.S0 v.1 ∧ G.Adj w.1 x then (1 : ℚ) else 0) -
      (∑ x : V, if x ∈ ce.R0 v.1 ∧ G.Adj w.1 x then (1 : ℚ) else 0) =
      (ce.theta : ℚ) * ce.D0Mat v w := by
    rw [ce.adjMatrix_mulVec_zVec_eq_sum v.1 w.1,
      ce.adjMatrix_mulVec_zVec_low_apply v.2 (ce.lowVert_ne_highVert v w).symm,
      ce.zVec_alt_eq_of_high v.1 w.2, ce.D0Mat_apply v w]
  have hzz := (ce.zVec_dot_eq_sum_inter v w).trans (ce.lemma5_1_b_dot_eq v w)
  have htheta := ce.theta_eq_k1_sub_k0_rat
  rw [htheta] at hAz
  have hD23 := ce.D2Mat_add_D3Mat_apply v w
  rw [Matrix.add_apply] at hD23
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hR0D3, hD0E1, hD23]
  simp only [mul_sub, mul_one]
  linarith

/-- Block matrix identity `E₀ D₁ + D₂ R₁ = k₁ (D₂ + D₃)`. -/
theorem prop5_3_b (ce : Counterexample G H) :
    ce.E0Mat * ce.D1Mat + ce.D2Mat * ce.R1Mat = (ce.k1 : ℚ) • (ce.D2Mat + ce.D3Mat) := by
  ext v w
  have hE0D1 : ∑ v' : ce.LowVert, ce.E0Mat v v' * ce.D1Mat v' w =
      (ce.k1 : ℚ) - ce.D1Mat v w -
        (∑ x : V, if x ∈ ce.S1 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) -
        (∑ x : V, if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then (1 : ℚ) else 0) := by
    simp only [E0Mat_apply, D1Mat_apply]
    have hsum1 : ∑ v' : ce.LowVert,
        (if v'.1 ≠ v.1 ∧ ¬ G.Adj v.1 v'.1 ∧ v'.1 ∉ ce.R0 v.1 then (1 : ℚ) else 0) *
          (if v'.1 ∈ ce.S1 w.1 then 1 else 0) =
        ∑ x : V, ((if x ∈ ce.S1 w.1 then (1 : ℚ) else 0) -
          (if x = v.1 ∧ x ∈ ce.S1 w.1 then 1 else 0) -
          (if x ∈ ce.S1 w.1 ∧ G.Adj v.1 x then 1 else 0) -
          (if x ∈ ce.R0 v.1 ∧ x ∈ ce.S1 w.1 then 1 else 0)) := by
      rw [← ce.sum_lowVert_eq_univ _ (fun x hx => by
        have hn : x ∉ ce.S1 w.1 := fun h => hx (ce.mem_S1_low h); simp [hn])]
      refine Finset.sum_congr rfl fun v' _ => ?_
      by_cases hs1 : v'.1 ∈ ce.S1 w.1
      · by_cases hveq : v'.1 = v.1
        · simp [hveq]
        · by_cases hadj : G.Adj v.1 v'.1
          · have hnr0 : v'.1 ∉ ce.R0 v.1 := fun h => ce.mem_R0_not_adj h hadj
            simp [hs1, hveq, hadj, hnr0]
          · by_cases hr0 : v'.1 ∈ ce.R0 v.1 <;> simp [hs1, hveq, hadj, hr0]
      · simp [hs1]
    have hD1eq : ∑ x : V, (if x = v.1 ∧ x ∈ ce.S1 w.1 then (1 : ℚ) else 0) =
        if v.1 ∈ ce.S1 w.1 then 1 else 0 := by
      rw [Finset.sum_eq_single v.1 (fun x _ hx => by simp [hx]) (by simp)]; simp
    rw [hsum1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_ite_mem_eq_card, ce.S1_card w.2, hD1eq]
  have hD2R1 : ∑ w' : ce.HighVert, ce.D2Mat v w' * ce.R1Mat w' w =
      (∑ x : V, if x ∈ ce.R1 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) -
        (∑ x : V, if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then (1 : ℚ) else 0) := by
    simp only [D2Mat_apply, R1Mat_apply]
    have hsum1 : ∑ w' : ce.HighVert,
        (if G.Adj v.1 w'.1 ∧ w'.1 ∉ ce.S0 v.1 then (1 : ℚ) else 0) *
          (if w.1 ∈ ce.R1 w'.1 then 1 else 0) =
        ∑ x : V, ((if x ∈ ce.R1 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) -
          (if x ∈ ce.S0 v.1 ∧ x ∈ ce.R1 w.1 then 1 else 0)) := by
      rw [← ce.sum_highVert_eq_univ _ (fun x hx => by
        have hn1 : x ∉ ce.R1 w.1 := fun h => hx (ce.mem_R1_high h)
        have hn2 : x ∉ ce.S0 v.1 := fun h => hx (ce.mem_S0_high h)
        simp [hn1, hn2])]
      refine Finset.sum_congr rfl fun w' _ => ?_
      have hsym := ce.lemma5_1_a_R1 w'.2 w.2
      by_cases hr1 : w'.1 ∈ ce.R1 w.1
      · by_cases hs0 : w'.1 ∈ ce.S0 v.1
        · have hadj : G.Adj v.1 w'.1 := ce.mem_S0_adj hs0
          simp [hr1, hsym.mpr hr1, hs0, hadj]
        · by_cases hadj : G.Adj v.1 w'.1 <;> simp [hr1, hsym.mpr hr1, hs0, hadj]
      · simp [hr1, show w.1 ∉ ce.R1 w'.1 from fun hc => hr1 (hsym.mp hc)]
    rw [hsum1, Finset.sum_sub_distrib]
  have hAz : (∑ x : V, if x ∈ ce.R1 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) -
      (∑ x : V, if x ∈ ce.S1 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) =
      -((ce.theta : ℚ) - 1) * ce.D1Mat v w := by
    change (∑ x : V, if x ∈ ce.S0 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) -
        (∑ x : V, if x ∈ ce.R0 w.1 ∧ G.Adj v.1 x then (1 : ℚ) else 0) = _
    rw [ce.adjMatrix_mulVec_zVec_eq_sum w.1 v.1,
      ce.adjMatrix_mulVec_zVec_high_apply w.2 (ce.lowVert_ne_highVert v w),
      ce.zVec_alt_low_eq_ite w.1 v.2, ce.D1Mat_apply v w]
    by_cases hs1 : v.1 ∈ ce.S1 w.1 <;> simp [hs1]
  have hzz := (ce.zVec_dot_eq_sum_inter v w).trans (ce.lemma5_1_b_dot_eq v w)
  have htheta := ce.theta_eq_k1_sub_k0_rat
  rw [htheta] at hAz
  have hD23 := ce.D2Mat_add_D3Mat_apply v w
  rw [Matrix.add_apply] at hD23
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hE0D1, hD2R1, hD23]
  simp only [mul_sub, mul_one] at hAz ⊢
  linarith

end Prop53

end Counterexample

end Section5

end Papers.arxiv_2611_13728

end
