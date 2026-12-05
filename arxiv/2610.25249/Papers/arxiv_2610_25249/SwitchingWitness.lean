module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2610_25249.WeaklyInteracting

/-!
# Smooth Switching Function and Nontrivial Interacting Spin-System Witness

This module provides two concrete non-vacuity and existence constructions for
Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) under standard Lean axioms:

- **Smooth switching function (`smoothSwitch`)**:
  an explicit `C^∞` switching function `f : ℝ → ℝ` with `f(t) = 0` for `t ≤ -1`, `f(t) = 1` for
  `t ≥ 0`, `f(t) ∈ [0, 1]` everywhere, and uniform bounds on all derivatives up to any order `k`
  (`contDiff_smoothSwitch`, `smoothSwitch_mem_Icc`, `smoothSwitch_eq_zero_of_le`,
  `smoothSwitch_eq_one_of_nonneg`, `exists_bound_iteratedDeriv_smoothSwitch`).
- **Nontrivial interacting `WeaklyInteractingSystem` witness
  (`exists_nontrivial_weaklyInteractingSystem`)**:
  for every `1 ≤ D`, `2 ≤ q`, `1 ≤ R`, `1 ≤ Cint`, and `a ∈ (0, 1)`, constructs the hypercube
  `Λ = [-R, R]^D ⊂ ℤ^D` (connected, `2 ≤ |Λ|`, with bulk site `0 ∈ Λ`) together with a
  `WeaklyInteractingSystem D q R Cint a Λ` having a strictly nonzero interaction term at the
  origin (`sys.j x₀ ≠ 0`).

## Source correspondence

- Smooth switching function `f` (Section 1.2 / Section 6): `smoothSwitch` and its properties.
- Non-vacuity of `WeaklyInteractingSystem` (Section 1.1, `\eqref{eq:H0def}`,
  `\eqref{eq:formbound}`): `exists_nontrivial_weaklyInteractingSystem`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Topology

/-! ### 1. Smooth Switching Function `smoothSwitch` -/

section SmoothSwitching

/-- Explicit smooth switching function `f(t) = Real.smoothTransition (t + 1)` satisfying
`f(t) = 0` for `t ≤ -1`, `f(t) = 1` for `t ≥ 0`, and `f(t) ∈ [0, 1]`. -/
def smoothSwitch (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1)

theorem smoothSwitch_def : smoothSwitch = fun t : ℝ => Real.smoothTransition (t + 1) := by
  rfl

@[simp]
theorem smoothSwitch_apply (t : ℝ) : smoothSwitch t = Real.smoothTransition (t + 1) := by
  rfl

theorem contDiff_smoothSwitch (k : ℕ) : ContDiff ℝ k smoothSwitch :=
  (Real.smoothTransition.contDiff (n := (k : ℕ∞))).comp (contDiff_id.add contDiff_const)

theorem smoothSwitch_mem_Icc (t : ℝ) : smoothSwitch t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg (t + 1), Real.smoothTransition.le_one (t + 1)⟩

theorem smoothSwitch_eq_zero_of_le (t : ℝ) (ht : t ≤ -1) : smoothSwitch t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothSwitch_eq_one_of_nonneg (t : ℝ) (ht : 0 ≤ t) : smoothSwitch t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma iteratedDeriv_const_succ :
    ∀ (m : ℕ) (c t : ℝ), iteratedDeriv (m + 1) (fun _ : ℝ => c) t = 0
  | 0, c, t => by simp [iteratedDeriv_one]
  | m + 1, c, t => by
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ => c) = fun _ : ℝ => (0 : ℝ) := by
      ext s; simp
    rw [h0]
    exact iteratedDeriv_const_succ m 0 t

private lemma iteratedDeriv_smoothSwitch_eq_zero_of_lt {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t < -1) :
    iteratedDeriv j smoothSwitch t = 0 := by
  have heq : smoothSwitch =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
      smoothSwitch_eq_zero_of_le s (le_of_lt hs)
  rw [heq.iteratedDeriv_eq]
  cases j with
  | zero => omega
  | succ m => exact iteratedDeriv_const_succ m 0 t

private lemma iteratedDeriv_smoothSwitch_eq_zero_of_pos {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : 0 < t) :
    iteratedDeriv j smoothSwitch t = 0 := by
  have heq : smoothSwitch =ᶠ[𝓝 t] fun _ : ℝ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
      smoothSwitch_eq_one_of_nonneg s (le_of_lt hs)
  rw [heq.iteratedDeriv_eq]
  cases j with
  | zero => omega
  | succ m => exact iteratedDeriv_const_succ m 1 t

private lemma exists_bound_iteratedDeriv_smoothSwitch_single (j : ℕ) :
    ∃ C > 0, ∀ t : ℝ, ‖iteratedDeriv j smoothSwitch t‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv j smoothSwitch) :=
    (contDiff_smoothSwitch j).continuous_iteratedDeriv j le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 0) hcont.continuousOn
  refine ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun t => ?_⟩
  by_cases hlt : t < -1
  · cases j with
    | zero =>
      rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (smoothSwitch_mem_Icc t).1]
      exact (smoothSwitch_mem_Icc t).2.trans (le_max_left 1 M)
    | succ m =>
      rw [iteratedDeriv_smoothSwitch_eq_zero_of_lt (Nat.succ_pos m) hlt, norm_zero]
      exact le_max_of_le_left zero_le_one
  · by_cases hgt : 0 < t
    · cases j with
      | zero =>
        rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (smoothSwitch_mem_Icc t).1]
        exact (smoothSwitch_mem_Icc t).2.trans (le_max_left 1 M)
      | succ m =>
        rw [iteratedDeriv_smoothSwitch_eq_zero_of_pos (Nat.succ_pos m) hgt, norm_zero]
        exact le_max_of_le_left zero_le_one
    · have hmem : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
      exact (hM t hmem).trans (le_max_right 1 M)

theorem exists_bound_iteratedDeriv_smoothSwitch (k : ℕ) :
    ∃ C > 0, ∀ j ≤ k, ∀ t : ℝ, ‖iteratedDeriv j smoothSwitch t‖ ≤ C := by
  choose C hC_pos hC using exists_bound_iteratedDeriv_smoothSwitch_single
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let M : ℝ := (Finset.range (k + 1)).sup' hne C
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (hC_pos 0)
      (Finset.le_sup' (f := C) (Finset.mem_range.mpr (Nat.succ_pos k)))
  refine ⟨M, hM_pos, fun j hj t => ?_⟩
  exact (hC j t).trans
    (Finset.le_sup' (f := C) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end SmoothSwitching

/-! ### 2. Nontrivial Interacting `WeaklyInteractingSystem` Witness -/

section WeaklyInteractingWitness

/-- Hypercube `[-R, R]^D ⊂ ℤ^D` used as a finite connected lattice domain containing a bulk site. -/
private def latticeCube (D R : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun _ : Fin D => Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma zero_mem_latticeCube (D R : ℕ) : (0 : Fin D → ℤ) ∈ latticeCube D R := by
  rw [latticeCube, Fintype.mem_piFinset]
  intro _
  rw [Finset.mem_Icc]
  simp only [Pi.zero_apply]
  exact ⟨by omega, by omega⟩

private lemma two_le_card_latticeCube {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    2 ≤ (latticeCube D R).card := by
  let e₀ : Fin D → ℤ := Pi.single ⟨0, hD⟩ (1 : ℤ)
  have h0 : (0 : Fin D → ℤ) ∈ latticeCube D R := zero_mem_latticeCube D R
  have he₀ : e₀ ∈ latticeCube D R := by
    rw [latticeCube, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    dsimp [e₀]
    by_cases hi : i = ⟨0, hD⟩
    · subst hi
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hi]
      omega
  have hne : (0 : Fin D → ℤ) ≠ e₀ := by
    intro heq
    have hval := congrFun heq ⟨0, hD⟩
    simp [e₀] at hval
  have hsub : ({(0 : Fin D → ℤ), e₀} : Finset (Fin D → ℤ)) ⊆ latticeCube D R := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact he₀
  have hcard : ({(0 : Fin D → ℤ), e₀} : Finset (Fin D → ℤ)).card = 2 := by
    rw [Finset.card_pair hne]
  exact hcard ▸ Finset.card_le_card hsub

private lemma origin_isLatticeBulkSite (D R : ℕ) :
    IsLatticeBulkSite (latticeCube D R) R ⟨0, zero_mem_latticeCube D R⟩ := by
  intro y hd
  rw [latticeCube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord : Int.natAbs ((0 : Fin D → ℤ) i - y i) ≤ R :=
    Combinatorics.Grid.intLInfDist_le_iff.mp
      ((Combinatorics.Grid.intLInfDist_le_intL1Dist (0 : Fin D → ℤ) y).trans
        ((SimpleGraph.intLatticeGraph_dist_eq_intL1Dist (0 : Fin D → ℤ) y) ▸
          Nat.cast_le.mp hd)) i
  simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg] at hcoord
  omega

private lemma latticeCube_connected (D R : ℕ) :
    IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) (latticeCube D R) := by
  let x₀ : latticeCube D R := ⟨0, zero_mem_latticeCube D R⟩
  have hreach_zero : ∀ (n : ℕ) (u : latticeCube D R),
      (∑ i : Fin D, Int.natAbs (u.1 i)) = n →
      (latticeInducedGraph (latticeCube D R)).Reachable u x₀ := by
    intro n
    induction n with
    | zero =>
      intro u hn
      have hu : u = x₀ := by
        apply Subtype.ext
        ext i
        have hi0 : Int.natAbs (u.1 i) = 0 := Nat.eq_zero_of_le_zero (hn ▸
          Finset.single_le_sum (f := fun j : Fin D => Int.natAbs (u.1 j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        change u.1 i = (0 : Fin D → ℤ) i
        simp only [Pi.zero_apply]
        omega
      exact hu ▸ SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro u hn
      have hex : ∃ i : Fin D, 0 < Int.natAbs (u.1 i) := by
        by_contra hall
        push Not at hall
        have h0 : (∑ i : Fin D, Int.natAbs (u.1 i)) = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let w : Fin D → ℤ :=
        Function.update u.1 i₀ (if 0 < u.1 i₀ then u.1 i₀ - 1 else u.1 i₀ + 1)
      have hw_mem : w ∈ latticeCube D R := by
        rw [latticeCube, Fintype.mem_piFinset]
        intro j
        have huj := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp u.2) j)
        rw [Finset.mem_Icc]
        dsimp [w]
        by_cases hj : j = i₀
        · subst hj
          rw [Function.update_self]
          split_ifs <;> omega
        · rw [Function.update_of_ne hj]
          exact huj
      have hadj : (latticeInducedGraph (latticeCube D R)).Adj u ⟨w, hw_mem⟩ := by
        change (SimpleGraph.intLatticeGraph D).Adj u.1 w
        rw [SimpleGraph.intLatticeGraph_adj, Finset.sum_eq_single i₀]
        · dsimp [w]
          rw [Function.update_self]
          split_ifs <;> rw [Int.abs_eq_natAbs] <;> omega
        · intro j _ hj
          dsimp [w]
          rw [Function.update_of_ne hj, sub_self, abs_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hrem : (∑ j : Fin D, Int.natAbs (w j)) = m := by
        have hsu := Finset.add_sum_erase Finset.univ
          (fun j : Fin D => Int.natAbs (u.1 j)) (Finset.mem_univ i₀)
        have hsw := Finset.add_sum_erase Finset.univ
          (fun j : Fin D => Int.natAbs (w j)) (Finset.mem_univ i₀)
        have her : (∑ j ∈ Finset.univ.erase i₀, Int.natAbs (w j)) =
            ∑ j ∈ Finset.univ.erase i₀, Int.natAbs (u.1 j) :=
          Finset.sum_congr rfl fun j hj => by
            dsimp [w]
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hi₀_w : Int.natAbs (w i₀) + 1 = Int.natAbs (u.1 i₀) := by
          dsimp [w]
          rw [Function.update_self]
          split_ifs <;> omega
        omega
      exact (SimpleGraph.Adj.reachable hadj).trans (ih ⟨w, hw_mem⟩ hrem)
  refine { preconnected := fun u v => ?_, nonempty := ⟨x₀⟩ }
  exact (hreach_zero _ u rfl).trans (hreach_zero _ v rfl).symm

/-- Diagonal on-site projector `diag(0, 1, ..., 1)` on `ℂ^q`. -/
private def diagExcitedProj (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun s : Fin q => ((if s.1 = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)

private lemma diagExcitedProj_posSemidef (q : ℕ) : (diagExcitedProj q).PosSemidef := by
  rw [diagExcitedProj, Matrix.posSemidef_diagonal_iff]
  intro s
  split_ifs
  · simp
  · simp

private lemma diagExcitedProj_eigenvalues₀ (q : ℕ) (k : Fin (Fintype.card (Fin q))) :
    (diagExcitedProj_posSemidef q).isHermitian.eigenvalues₀ k =
      if k.1 + 1 = q then 0 else 1 := by
  let hA := (diagExcitedProj_posSemidef q).isHermitian
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let e : Fin q ≃ Fin (Fintype.card (Fin q)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin q).symm)
  let b : OrthonormalBasis (Fin (Fintype.card (Fin q))) ℂ (EuclideanSpace ℂ (Fin q)) :=
    (EuclideanSpace.basisFun (Fin q) ℂ).reindex e
  let lam : Fin (Fintype.card (Fin q)) → ℝ := fun j => if j.1 + 1 = q then 0 else 1
  have hanti : Antitone lam := by
    intro i j hij
    dsimp [lam]
    split_ifs with hj hi
    · exact le_rfl
    · exact zero_le_one
    · have : i.1 ≤ j.1 := hij
      have hjl : j.1 < q := by simpa using j.2
      omega
    · exact le_rfl
  have heig : ∀ j : Fin (Fintype.card (Fin q)),
      Matrix.toEuclideanLin (diagExcitedProj q) (b j) = ((lam j : ℝ) : ℂ) • b j := by
    intro j
    let s : Fin q := e.symm j
    have hs_zero : s.1 = 0 ↔ j.1 + 1 = q := by
      have h1 : (e s).1 = j.1 := by simp [s]
      have h2 : (e s).1 = q - (s.1 + 1) := by
        simp [e, Fin.revPerm, Fin.rev]
      have hs_lt : s.1 < q := s.2
      have hj_lt : j.1 < q := by simpa using j.2
      omega
    have hbj : b j = EuclideanSpace.basisFun (Fin q) ℂ s := by
      simp [b, s]
    rw [hbj, EuclideanSpace.basisFun_apply]
    ext r
    change (diagExcitedProj q *ᵥ (EuclideanSpace.single s (1 : ℂ)).ofLp) r =
      ((lam j : ℝ) : ℂ) * (EuclideanSpace.single s (1 : ℂ)).ofLp r
    rw [diagExcitedProj, Matrix.mulVec_diagonal]
    by_cases hrs : r = s
    · subst hrs
      simp only [lam, hs_zero]
    · have h0 : (EuclideanSpace.single s (1 : ℂ)).ofLp r = 0 := by
        change Pi.single (M := fun _ => ℂ) s (1 : ℂ) r = 0
        exact Pi.single_eq_of_ne (M := fun _ => ℂ) hrs (1 : ℂ)
      rw [h0, mul_zero, mul_zero]
  have heq := hsym.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b hanti heig
  simpa only [Matrix.IsHermitian.eigenvalues₀, lam] using congrFun heq k

private lemma norm_diagExcitedProj_le_one (q : ℕ) : ‖diagExcitedProj q‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro v
  rw [one_mul]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun s _ => ?_
    change ‖(diagExcitedProj q *ᵥ v.ofLp) s‖ ^ 2 ≤ ‖v.ofLp s‖ ^ 2
    have hval : (diagExcitedProj q *ᵥ v.ofLp) s =
        ((if s.1 = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) * v.ofLp s := by
      simp [diagExcitedProj, Matrix.mulVec_diagonal]
    rw [hval]
    split_ifs
    · simp
    · simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_onSiteSingletonOp_diag_le_one {D q : ℕ} {Λ : Finset (Fin D → ℤ)} (x : Λ) :
    ‖onSiteSingletonOp (fun _ : Fin D → ℤ => diagExcitedProj q) {x} (Finset.card_singleton x)‖ ≤
      1 := by
  let e : (({x} : Finset Λ) → Fin q) ≃ Fin q :=
    { toFun := fun σ => σ ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun c _ => c
      left_inv := fun σ => by
        ext ⟨y, hy⟩
        rw [Finset.mem_singleton] at hy
        subst hy
        rfl
      right_inv := fun _ => rfl }
  have hsub :
      onSiteSingletonOp (fun _ : Fin D → ℤ => diagExcitedProj q) {x} (Finset.card_singleton x) =
        (diagExcitedProj q).submatrix e e := by
    ext σ τ
    rw [onSiteSingletonOp_def]
    dsimp only [Matrix.submatrix_apply]
    have h0 : ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0) =
        ⟨x, Finset.mem_singleton_self x⟩ := by
      apply Subtype.ext
      exact Finset.mem_singleton.mp
        ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0).2
    rw [h0]
    rfl
  rw [hsub, ← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro v
  rw [one_mul]
  let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 fun c => v.ofLp (e.symm c)
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm fun σ => ‖v.ofLp σ‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
  have hmul : ∀ σ : ({x} : Finset Λ) → Fin q,
      (((diagExcitedProj q).submatrix e e) *ᵥ v.ofLp) σ = (diagExcitedProj q *ᵥ w.ofLp) (e σ) := by
    intro σ
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w]
    have hcomp := Equiv.sum_comp e fun c => diagExcitedProj q (e σ) c * v.ofLp (e.symm c)
    simpa only [Equiv.symm_apply_apply] using hcomp
  have hlhs_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((diagExcitedProj q).submatrix e e) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q) w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre : (∑ σ : ({x} : Finset Λ) → Fin q,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ((diagExcitedProj q).submatrix e e) v).ofLp σ‖ ^ 2) =
        ∑ σ : ({x} : Finset Λ) → Fin q,
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q) w).ofLp (e σ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      change ‖(((diagExcitedProj q).submatrix e e) *ᵥ v.ofLp) σ‖ ^ 2 =
        ‖(diagExcitedProj q *ᵥ w.ofLp) (e σ)‖ ^ 2
      rw [hmul]
    rw [hre]
    exact (Equiv.sum_comp e fun c =>
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q) w).ofLp c‖ ^ 2).le
  have hhw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q) w‖ ≤ ‖w‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (diagExcitedProj q)) w
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (norm_diagExcitedProj_le_one q)
      (norm_nonneg w)).trans_eq (one_mul _))
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlhs_sq).trans (hhw.trans_eq hw_norm)

/-- Explicit nontrivial interacting `WeaklyInteractingSystem` witness on the hypercube
`Λ = [-R, R]^D` with `2 ≤ |Λ|`, bulk site `0 ∈ Λ`, and nonzero interaction `sys.j x₀ ≠ 0`. -/
theorem exists_nontrivial_weaklyInteractingSystem {D q R : ℕ} {Cint a : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 1 ≤ Cint) (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Λ : Finset (Fin D → ℤ)) (x₀ : Λ),
      IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ ∧
      2 ≤ Λ.card ∧
      IsLatticeBulkSite Λ R x₀ ∧
      ∃ sys : WeaklyInteractingSystem D q R Cint a Λ, sys.j x₀ ≠ 0 := by
  let Λ : Finset (Fin D → ℤ) := latticeCube D R
  let x₀ : Λ := ⟨0, zero_mem_latticeCube D R⟩
  have : Nonempty Λ := ⟨x₀⟩
  have hκ1 : 1 ≤ kappaR Λ R := one_le_kappaR R
  have hκ_pos : (0 : ℝ) < (kappaR Λ R : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := a / (2 * (kappaR Λ R : ℝ))
  have hc_pos : 0 < c := div_pos ha.1 (by positivity)
  let h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ := fun _ => diagExcitedProj q
  let j : ∀ x : Λ, LocalAlg (Fin q) (graphBall (latticeInducedGraph Λ) (R : ℝ) x) :=
    fun x => (c : ℂ) • noninteractingLocalHam h (graphBall (latticeInducedGraph Λ) (R : ℝ) x)
  have hj_herm : ∀ x : Λ, (j x).IsHermitian := by
    intro x
    have hnon : (noninteractingLocalHam h
        (graphBall (latticeInducedGraph Λ) (R : ℝ) x)).IsHermitian := by
      rw [noninteractingLocalHam_def, isHermitian_iff_isSelfAdjoint]
      refine isSelfAdjoint_sum _ fun z _ => ?_
      have hsing : (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1)).IsHermitian :=
        (diagExcitedProj_posSemidef q).isHermitian.submatrix _
      exact hsing.isSelfAdjoint.map _
    change ((c : ℂ) • noninteractingLocalHam h (graphBall (latticeInducedGraph Λ) (R : ℝ) x))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hnon.eq]
  have hj_norm : ∀ x : Λ, ‖j x‖ ≤ Cint := by
    intro x
    let Bx := graphBall (latticeInducedGraph Λ) (R : ℝ) x
    have hBx_le : (Bx.card : ℝ) ≤ (kappaR Λ R : ℝ) := by
      exact_mod_cast Finset.le_sup
        (f := fun y : Λ => (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card) (Finset.mem_univ x)
    have hham_norm : ‖noninteractingLocalHam h Bx‖ ≤ (Bx.card : ℝ) := by
      rw [noninteractingLocalHam_def]
      calc ‖∑ z ∈ Bx.attach, localEmbed (Finset.singleton_subset_iff.mpr z.2)
              (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1))‖
          ≤ ∑ z ∈ Bx.attach, ‖localEmbed (Finset.singleton_subset_iff.mpr z.2)
              (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1))‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ Bx.attach, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            exact (QuantumSpin.l2_opNorm_inclusion_le _ _).trans
              (norm_onSiteSingletonOp_diag_le_one z.1)
        _ = (Bx.card : ℝ) := by simp
    calc ‖j x‖
        = ‖(c : ℂ)‖ * ‖noninteractingLocalHam h Bx‖ := norm_smul _ _
      _ = c * ‖noninteractingLocalHam h Bx‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      _ ≤ c * (Bx.card : ℝ) := mul_le_mul_of_nonneg_left hham_norm hc_pos.le
      _ ≤ c * (kappaR Λ R : ℝ) := mul_le_mul_of_nonneg_left hBx_le hc_pos.le
      _ = a / 2 := by
          dsimp [c]
          field_simp [hκ_pos.ne']
      _ ≤ 1 := by linarith [ha.2]
      _ ≤ Cint := hCint
  have hform : ∀ (x : Λ), IsLatticeBulkSite Λ R x →
      ∀ ψ : (↥(Finset.univ : Finset Λ) → Fin q) → ℂ,
        ‖star ψ ⬝ᵥ
            ((localEmbed (Finset.subset_univ (graphBall (latticeInducedGraph Λ) (R : ℝ) x))
              (j x)) *ᵥ ψ)‖ ≤
          (a / (kappaR Λ R : ℝ)) *
            ‖star ψ ⬝ᵥ
              ((∑ z ∈ (graphBall (latticeInducedGraph Λ) (R : ℝ) x).attach,
                localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
                  (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1))) *ᵥ ψ)‖ := by
    intro x _ ψ
    let Bx := graphBall (latticeInducedGraph Λ) (R : ℝ) x
    let HB : LocalAlg (Fin q) (Finset.univ : Finset Λ) :=
      ∑ z ∈ Bx.attach,
        localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
          (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1))
    have hEq : localEmbed (Finset.subset_univ Bx) (j x) = (c : ℂ) • HB := by
      dsimp only [j, HB]
      rw [noninteractingLocalHam_def, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      exact TauCeti.QuantumSpin.inclusion_inclusion (Finset.singleton_subset_iff.mpr z.2)
        (Finset.subset_univ Bx) _
    rw [hEq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp [c]
    have h2 : (a / (2 * (kappaR Λ R : ℝ))) = (a / (kappaR Λ R : ℝ)) / 2 := by ring
    rw [h2]
    have hpos : 0 ≤ a / (kappaR Λ R : ℝ) := div_nonneg ha.1.le hκ_pos.le
    linarith
  let sys : WeaklyInteractingSystem D q R Cint a Λ :=
    { h := h
      h_posSemidef := fun _ => diagExcitedProj_posSemidef q
      h_ground_zero := fun _ hq' => by
        rw [diagExcitedProj_eigenvalues₀]
        have : q - 1 + 1 = q := by omega
        simp [this]
      h_gap_one := fun _ hq' => by
        rw [diagExcitedProj_eigenvalues₀]
        have : q - 2 + 1 ≠ q := by omega
        simp [this]
      h_norm_le := fun _ => (norm_diagExcitedProj_le_one q).trans hCint
      j := j
      j_herm := hj_herm
      j_norm_le := hj_norm
      form_bound := hform }
  have hj_ne : sys.j x₀ ≠ 0 := by
    intro hzero
    let Bx₀ := graphBall (latticeInducedGraph Λ) (R : ℝ) x₀
    let σ₁ : Bx₀ → Fin q := fun _ => ⟨1, by omega⟩
    have hentry : (sys.j x₀) σ₁ σ₁ = (c : ℂ) * (Bx₀.card : ℂ) := by
      change ((c : ℂ) • noninteractingLocalHam h Bx₀) σ₁ σ₁ = _
      rw [Matrix.smul_apply, smul_eq_mul]
      congr 1
      rw [noninteractingLocalHam_def, Matrix.sum_apply]
      have hterm : ∀ z ∈ Bx₀.attach,
          localEmbed (Finset.singleton_subset_iff.mpr z.2)
            (onSiteSingletonOp h {z.1} (Finset.card_singleton z.1)) σ₁ σ₁ = 1 := by
        intro z _
        rw [localEmbed_def, TauCeti.QuantumSpin.inclusion_apply]
        have hall : ∀ y : Bx₀, (y : Λ) ∉ ({z.1} : Finset Λ) → σ₁ y = σ₁ y := fun _ _ => rfl
        rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]
        rw [onSiteSingletonOp_def]
        dsimp only [Matrix.submatrix_apply, h, diagExcitedProj, Matrix.diagonal_apply, σ₁]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
    have h0entry : (sys.j x₀) σ₁ σ₁ = 0 := by rw [hzero]; rfl
    rw [hentry] at h0entry
    have hcard_pos : 0 < Bx₀.card :=
      Finset.card_pos.mpr ⟨x₀, self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) x₀⟩
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hB_ne : (Bx₀.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    exact mul_ne_zero hc_ne hB_ne h0entry
  exact ⟨Λ, x₀, latticeCube_connected D R, two_le_card_latticeCube hD hR,
    origin_isLatticeBulkSite D R, sys, hj_ne⟩

end WeaklyInteractingWitness

end Papers.arxiv_2610_25249
