module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.Basic

/-!
# One-Spin-Wave Eigenstates of the Ferromagnetic Heisenberg Hamiltonian

This module proves the directed nearest-neighbor bond decomposition `heisenbergHam_eq_sum_dir` for
`L ≥ 3`, the commutator `[H_Λ, ∑ x, a x • S^+_x]`, and the exact one-magnon eigenstate identity
`H_Λ S^+(k) Ω = S ε(k) S^+(k) Ω` (`heisenbergHam_spinWaveOp_vacuum`) for `L ≠ 2`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, Section 1.2
  (lines 225–240, `\eqref{def:disprel}`, `\eqref{S^+}`).

## Formalization Notes

At `L = 2`, the unordered nearest-neighbor graph `latticeGraph d 2` has degree `d` rather than
`2d`, so `H_Λ S^+(k) Ω = S ε(k) S^+(k) Ω` requires `L ≠ 2` (holding for `L = 1` and all `L ≥ 3`,
which covers every theorem in the paper).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

section OneSpinWave

private lemma zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma zmod_two_ne_zero {L : ℕ} (hL : 3 ≤ L) : (2 : ZMod L) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  have : NeZero L := ⟨by omega⟩
  rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) from rfl,
    ZMod.val_natCast, Nat.mod_eq_of_lt hL] at hval
  omega

/-- Shifting coordinate `j` of a site by `+1` yields a distinct site whenever `2 ≤ L`. -/
theorem site_update_add_one_ne {d L : ℕ} (hL : 2 ≤ L) (x : Site d L) (j : Fin d) :
    x ≠ Function.update x j (x j + 1) := by
  intro heq
  have := congrFun heq j
  simp only [Function.update_self] at this
  have h0 : (1 : ZMod L) = 0 := by
    have := congrArg (fun z ↦ z - x j) this
    simpa using this.symm
  exact zmod_one_ne_zero hL h0

/-- For `L ≥ 3`, the undirected bond sum `heisenbergHam` equals the directed sum over
`(x, j) : Site d L × Fin d`. -/
theorem heisenbergHam_eq_sum_dir (d L twoS : ℕ) [NeZero L] (hL : 3 ≤ L) :
    heisenbergHam d L twoS = ∑ x : Site d L, ∑ j : Fin d,
      heisenbergBondPMOp d L twoS x (Function.update x j (x j + 1)) := by
  classical
  rw [heisenbergHam_eq_heisenbergHamPM, heisenbergHamPM_def, ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (fun (p : Site d L × Fin d) _ ↦
      s(p.1, Function.update p.1 p.2 (p.1 p.2 + 1))) ?hi ?hinj ?hsurj ?hf).symm
  · intro ⟨x, j⟩ _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, latticeGraph_adj_iff]
    exact ⟨j, Or.inl rfl, site_update_add_one_ne (by omega) x j⟩
  · intro ⟨x₁, j₁⟩ _ ⟨x₂, j₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    dsimp only at heq
    rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst hx
      by_cases hj : j₁ = j₂
      · subst hj; rfl
      · have := congrFun hy j₁
        rw [Function.update_self, Function.update_of_ne hj] at this
        have h0 : (1 : ZMod L) = 0 := by
          have := congrArg (fun z ↦ z - x₁ j₁) this
          simpa using this
        exact absurd h0 (zmod_one_ne_zero (by omega))
    · have hj : j₁ = j₂ := by
        by_contra hne
        have h1 := congrFun hx j₁
        have h2 := congrFun hy j₁
        rw [Function.update_of_ne hne] at h1
        rw [Function.update_self] at h2
        rw [← h1] at h2
        have h0 : (1 : ZMod L) = 0 := by
          have := congrArg (fun z ↦ z - x₁ j₁) h2
          simpa using this
        exact absurd h0 (zmod_one_ne_zero (by omega))
      subst hj
      have h1 := congrFun hx j₁
      have h2 := congrFun hy j₁
      rw [Function.update_self] at h1 h2
      have h12 : x₁ j₁ = (x₁ j₁ + 1) + 1 := by
        calc x₁ j₁ = x₂ j₁ + 1 := h1
          _ = (x₁ j₁ + 1) + 1 := by rw [h2]
      have h0 : (2 : ZMod L) = 0 := by
        have := congrArg (fun z ↦ z - x₁ j₁) h12
        simpa [add_assoc, one_add_one_eq_two] using this.symm
      exact absurd h0 (zmod_two_ne_zero hL)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (latticeGraph d L).Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rw [latticeGraph_adj_iff] at hadj
      obtain ⟨j, hxy, _⟩ := hadj
      rcases hxy with rfl | rfl
      · exact ⟨(x, j), Finset.mem_univ _, rfl⟩
      · refine ⟨(Function.update x j (x j - 1), j), Finset.mem_univ _, ?_⟩
        have hback : Function.update (Function.update x j (x j - 1)) j
            (Function.update x j (x j - 1) j + 1) = x := by
          ext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        rw [hback, Sym2.eq_swap]
  · intro ⟨x, j⟩ _; rfl

/-- General commutator of `H_Λ` with any single-site spin-raising linear combination
`∑ x, a x • S^+_x` for `L ≥ 3`. -/
theorem comm_heisenbergHam_linearSpinPlus {d L twoS : ℕ} [NeZero L] (hL : 3 ≤ L)
    (a : Site d L → ℂ) :
    let Op := ∑ x : Site d L, a x • spinPlusAt d L twoS x
    (heisenbergHam d L twoS).comp Op - Op.comp (heisenbergHam d L twoS) =
      ∑ x : Site d L, ∑ j : Fin d, (a x - a (Function.update x j (x j + 1))) •
        ((spinThreeAt d L twoS x).comp
            (spinPlusAt d L twoS (Function.update x j (x j + 1))) -
          (spinPlusAt d L twoS x).comp
            (spinThreeAt d L twoS (Function.update x j (x j + 1)))) := by
  intro Op
  rw [heisenbergHam_eq_sum_dir d L twoS hL]
  change (∑ x : Site d L, ∑ j : Fin d,
      heisenbergBondPMOp d L twoS x (Function.update x j (x j + 1))) *
      (∑ x : Site d L, a x • spinPlusAt d L twoS x) -
    (∑ x : Site d L, a x • spinPlusAt d L twoS x) *
      (∑ x : Site d L, ∑ j : Fin d,
        heisenbergBondPMOp d L twoS x (Function.update x j (x j + 1))) = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let v := Function.update u j (u j + 1)
  have huv : u ≠ v := site_update_add_one_ne (by omega) u j
  let Huv := heisenbergBondPMOp d L twoS u v
  let S := (Finset.univ : Finset (Site d L)) \ {u, v}
  have hsum : ∀ F : Site d L → (SpinChainSpace d L twoS →L[ℂ] SpinChainSpace d L twoS),
      (∑ z : Site d L, F z) = F u + F v + ∑ z ∈ S, F z := by
    intro F
    have hdisj : Disjoint ({u, v} : Finset (Site d L)) S := disjoint_sdiff_self_right
    have hunion : ({u, v} : Finset (Site d L)) ∪ S = Finset.univ := by simp [S]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair huv]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  rw [hsum]
  have hrest : ∑ z ∈ S, a z • (Huv * spinPlusAt d L twoS z - spinPlusAt d L twoS z * Huv) =
      0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz' : z ≠ u ∧ z ≠ v := by simpa [S] using hz
    have hc : Huv * spinPlusAt d L twoS z = spinPlusAt d L twoS z * Huv :=
      comm_heisenbergBondPMOp_spinPlusAt_of_ne hz'.1 hz'.2
    rw [hc, sub_self, smul_zero]
  rw [hrest, add_zero]
  have hu := comm_heisenbergBondPMOp_spinPlusAt (d := d) (L := L) (twoS := twoS) huv
  have hv := comm_heisenbergBondPMOp_spinPlusAt (d := d) (L := L) (twoS := twoS) huv.symm
  rw [heisenbergBondPMOp_symm d L twoS huv.symm] at hv
  have h3pu : (spinThreeAt d L twoS v).comp (spinPlusAt d L twoS u) =
      (spinPlusAt d L twoS u).comp (spinThreeAt d L twoS v) := by
    simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ huv.symm
  have h3pv : (spinPlusAt d L twoS v).comp (spinThreeAt d L twoS u) =
      (spinThreeAt d L twoS u).comp (spinPlusAt d L twoS v) := by
    simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ huv.symm
  change a u • (Huv.comp (spinPlusAt d L twoS u) - (spinPlusAt d L twoS u).comp Huv) +
      a v • (Huv.comp (spinPlusAt d L twoS v) - (spinPlusAt d L twoS v).comp Huv) = _
  rw [hu, hv, h3pu, h3pv]
  dsimp [v]
  simp only [smul_sub, sub_smul]
  abel

/-- Plane-wave phase factor `e^{2π i (k · x) / L}` on `Site d L`. -/
noncomputable def sitePhase (d L : ℕ) (k : Fin d → ℤ) (x : Site d L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (∑ j : Fin d, (k j : ℂ) * ((x j).val : ℂ)) / L)

theorem sitePhase_def (d L : ℕ) (k : Fin d → ℤ) (x : Site d L) :
    sitePhase d L k x = Complex.exp (2 * Real.pi * Complex.I *
      (∑ j : Fin d, (k j : ℂ) * ((x j).val : ℂ)) / L) := by rfl

/-- Shifting site coordinate `j` by `+1` multiplies `sitePhase` by `e^{2π i k_j / L}`. -/
theorem site_phase_step (d L : ℕ) [NeZero L] (k : Fin d → ℤ) (x : Site d L) (j : Fin d) :
    sitePhase d L k (Function.update x j (x j + 1)) =
      sitePhase d L k x * Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / L) := by
  rw [sitePhase_def, sitePhase_def]
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hval : ((x j + 1).val : ℂ) - ((x j).val : ℂ) = 1 -
      if (x j).val + 1 < L then (0 : ℂ) else (L : ℂ) := by
    have hlt := (x j).val_lt
    have hmod : (x j + 1).val = ((x j).val + 1) % L := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [hmod]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]; push_cast; ring
    · have hsub : (x j).val + 1 - L < L := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub, Nat.cast_sub (by omega)]
      push_cast; ring
  have hsum_diff :
      (∑ m : Fin d, (k m : ℂ) * (((Function.update x j (x j + 1)) m).val : ℂ)) -
        (∑ m : Fin d, (k m : ℂ) * ((x m).val : ℂ)) =
        (k j : ℂ) - (k j : ℂ) * (if (x j).val + 1 < L then 0 else (L : ℂ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · rw [Function.update_self, ← mul_sub, hval]; ring
    · intro m _ hm
      rw [Function.update_of_ne hm, sub_self]
    · simp
  rw [← Complex.exp_add]
  have harg : 2 * Real.pi * Complex.I *
      (∑ m : Fin d, (k m : ℂ) * (((Function.update x j (x j + 1)) m).val : ℂ)) / L =
      (2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * ((x m).val : ℂ)) / L +
        2 * Real.pi * Complex.I * (k j : ℂ) / L) -
      (if (x j).val + 1 < L then 0 else ((k j : ℂ) * (2 * Real.pi * Complex.I))) := by
    split_ifs with hlt
    · have := congrArg (fun z ↦ z * (2 * Real.pi * Complex.I / L)) hsum_diff
      simp only [hlt, ↓reduceIte, mul_zero, sub_zero] at this
      linear_combination this
    · have := congrArg (fun z ↦ z * (2 * Real.pi * Complex.I / L)) hsum_diff
      simp only [hlt, ↓reduceIte] at this
      field_simp [hL0] at this ⊢
      linear_combination this
  rw [harg]
  split_ifs
  · simp
  · rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      show (k j : ℂ) * (2 * Real.pi * Complex.I) = ↑(k j) * (2 * Real.pi * Complex.I) from rfl,
      Complex.exp_int_mul_two_pi_mul_I, inv_one, mul_one]

/-- Discrete integration-by-parts identity equating the bond difference sum with
`ε(k) ∑ x, sitePhase d L k x • v x`. -/
theorem sum_phase_diff_spinPlus_eq {d L twoS : ℕ} [NeZero L]
    (k : Fin d → ℤ) (v : Site d L → SpinChainSpace d L twoS) :
    ∑ x : Site d L, ∑ j : Fin d,
        (sitePhase d L k x - sitePhase d L k (Function.update x j (x j + 1))) •
          (v x - v (Function.update x j (x j + 1))) =
      (magnonDispersion d L k : ℂ) • ∑ x : Site d L, sitePhase d L k x • v x := by
  let a := sitePhase d L k
  rw [Finset.sum_comm]
  have hper_j : ∀ j : Fin d,
      ∑ x : Site d L, (a x - a (Function.update x j (x j + 1))) •
        (v x - v (Function.update x j (x j + 1))) =
      (2 * (1 - Real.cos (2 * Real.pi * (k j : ℝ) / L)) : ℂ) •
        ∑ x : Site d L, a x • v x := by
    intro j
    let ω := Complex.exp (2 * Real.pi * Complex.I * (k j : ℂ) / L)
    have ha_step : ∀ x, a (Function.update x j (x j + 1)) = a x * ω :=
      fun x ↦ site_phase_step d L k x j
    have hstep_sum : ∀ f : Site d L → SpinChainSpace d L twoS,
        ∑ x : Site d L, f (Function.update x j (x j + 1)) = ∑ x : Site d L, f x := by
      intro f
      let e : Site d L ≃ Site d L :=
        { toFun := fun x ↦ Function.update x j (x j + 1)
          invFun := fun x ↦ Function.update x j (x j - 1)
          left_inv := fun x ↦ by ext m; by_cases hm : m = j <;> simp [hm]
          right_inv := fun x ↦ by ext m; by_cases hm : m = j <;> simp [hm] }
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hsplit : ∑ x : Site d L, (a x - a (Function.update x j (x j + 1))) •
        (v x - v (Function.update x j (x j + 1))) =
        ∑ x : Site d L, (a x • v x + (a x * ω) • v (Function.update x j (x j + 1))) -
          ∑ x : Site d L, ((a x * ω) • v x + a x • v (Function.update x j (x j + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ha_step x, smul_sub, sub_smul, sub_smul]
      abel
    have h1 : ∑ x : Site d L, (a x * ω) • v (Function.update x j (x j + 1)) =
        ∑ x : Site d L, a x • v x := by
      rw [← hstep_sum (fun y ↦ a y • v y)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ha_step x]
    have h2 : ∑ x : Site d L, a x • v (Function.update x j (x j + 1)) =
        ω⁻¹ • ∑ x : Site d L, a x • v x := by
      rw [Finset.smul_sum, ← hstep_sum (fun y ↦ ω⁻¹ • (a y • v y))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ha_step x, smul_smul]
      congr 1
      have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
      field_simp [hω0]
    have h3 : ∑ x : Site d L, (a x * ω) • v x = ω • ∑ x : Site d L, a x • v x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
    have hcos : 2 - (ω + ω⁻¹) = (2 * (1 - Real.cos (2 * Real.pi * (k j : ℝ) / L)) : ℂ) := by
      have hω_inv : ω⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (k j : ℂ) / L)) :=
        (Complex.exp_neg _).symm
      rw [hω_inv]
      have hω1 : ω = Complex.exp (((2 * Real.pi * (k j : ℝ) / L : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω]; congr 1; push_cast; ring
      have hω2 : Complex.exp (-(2 * Real.pi * Complex.I * (k j : ℂ) / L)) =
          Complex.exp (((-(2 * Real.pi * (k j : ℝ) / L) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [hω1, hω2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [← hcos]
    simp only [← two_smul ℂ, sub_smul, add_smul]
  calc ∑ j : Fin d, ∑ x : Site d L, (a x - a (Function.update x j (x j + 1))) •
          (v x - v (Function.update x j (x j + 1)))
    _ = ∑ j : Fin d, (2 * (1 - Real.cos (2 * Real.pi * (k j : ℝ) / L)) : ℂ) •
          ∑ x : Site d L, a x • v x := Finset.sum_congr rfl fun j _ ↦ hper_j j
    _ = (magnonDispersion d L k : ℂ) • ∑ x : Site d L, a x • v x := by
          rw [← Finset.sum_smul, magnonDispersion_def]
          push_cast
          simp only [← Finset.mul_sum]

/-- One-spin-wave state `S^+(k) Ω` is an exact eigenstate of `H_Λ` with energy `S ε(k)`
(`L ≠ 2`). -/
theorem heisenbergHam_spinWaveOp_vacuum (d L twoS : ℕ) [NeZero L] (hL : L ≠ 2)
    (k : Fin d → ℤ) :
    heisenbergHam d L twoS (spinWaveOp d L twoS k (vacuumState d L twoS)) =
      ((spinVal twoS * magnonDispersion d L k : ℝ) : ℂ) •
        spinWaveOp d L twoS k (vacuumState d L twoS) := by
  by_cases hL1 : L = 1
  · subst hL1
    classical
    have hedge : ∀ e ∈ (latticeGraph d 1).edgeFinset, False := by
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact ((SimpleGraph.mem_edgeFinset.mp he).ne (Subsingleton.elim x y))
    have hH : heisenbergHam d 1 twoS = 0 := by
      rw [heisenbergHam_def]
      exact Finset.sum_eq_zero fun e he ↦ False.elim (hedge e he)
    have hdisp : magnonDispersion d 1 k = 0 := by
      rw [magnonDispersion_def]
      refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun j _ ↦ ?_)
      simp only [Nat.cast_one, div_one, sub_eq_zero]
      rw [show (2 * Real.pi * (k j : ℝ)) = (k j : ℝ) * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi]
    rw [hH, hdisp, mul_zero]
    simp
  · have hL3 : 3 ≤ L := by have := NeZero.pos L; omega
    have hS : spinWaveOp d L twoS k =
        ∑ x : Site d L, sitePhase d L k x • spinPlusAt d L twoS x := by
      rw [spinWaveOp_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sitePhase_def]
    have hcomm := congrArg (fun f ↦ f (vacuumState d L twoS))
      (comm_heisenbergHam_linearSpinPlus (twoS := twoS) hL3 (sitePhase d L k))
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      heisenbergHam_vacuum, map_zero, sub_zero, sum_apply, smul_apply] at hcomm
    rw [hS, sum_apply]
    simp only [smul_apply]
    rw [hcomm]
    have hvac_term : ∀ u v : Site d L, u ≠ v →
        (spinThreeAt d L twoS u) ((spinPlusAt d L twoS v) (vacuumState d L twoS)) -
          (spinPlusAt d L twoS u) ((spinThreeAt d L twoS v) (vacuumState d L twoS)) =
          (spinVal twoS : ℂ) •
            (spinPlusAt d L twoS u (vacuumState d L twoS) -
              spinPlusAt d L twoS v (vacuumState d L twoS)) := by
      intro u v huv
      have h3u : (spinThreeAt d L twoS u).comp (spinPlusAt d L twoS v) =
          (spinPlusAt d L twoS v).comp (spinThreeAt d L twoS u) := by
        simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ huv
      have h1 := congrArg (fun f ↦ f (vacuumState d L twoS)) h3u
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [h1, spinThreeAt_vacuum, spinThreeAt_vacuum, map_smul, map_smul, smul_sub]
      simp [neg_smul, add_comm, sub_eq_add_neg]
    calc ∑ x : Site d L, ∑ j : Fin d,
          (sitePhase d L k x - sitePhase d L k (Function.update x j (x j + 1))) •
            ((spinThreeAt d L twoS x) ((spinPlusAt d L twoS (Function.update x j (x j + 1)))
                (vacuumState d L twoS)) -
              (spinPlusAt d L twoS x) ((spinThreeAt d L twoS (Function.update x j (x j + 1)))
                (vacuumState d L twoS)))
      _ = (spinVal twoS : ℂ) • ∑ x : Site d L, ∑ j : Fin d,
            (sitePhase d L k x - sitePhase d L k (Function.update x j (x j + 1))) •
              (spinPlusAt d L twoS x (vacuumState d L twoS) -
                spinPlusAt d L twoS (Function.update x j (x j + 1)) (vacuumState d L twoS)) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hvac_term x (Function.update x j (x j + 1))
              (site_update_add_one_ne (by omega) x j), smul_comm]
      _ = ((spinVal twoS * magnonDispersion d L k : ℝ) : ℂ) •
            ∑ x : Site d L, sitePhase d L k x • spinPlusAt d L twoS x (vacuumState d L twoS) := by
            rw [sum_phase_diff_spinPlus_eq, smul_smul]
            push_cast
            rfl

/-- Erratum witness for Section 1.2 at `L = 2`: on the two-site periodic chain (`d = 1, L = 2,
S = 1/2`), `latticeGraph 1 2` has a single unordered edge `{0, 1}`, so for `k = 1` the one-magnon
state `S^+(1) Ω` has eigenvalue `1` under `H_Λ` rather than `S ε(1) = 2`. -/
theorem oneSpinWave_L2_counterexample :
    heisenbergHam 1 2 1 (spinWaveOp 1 2 1 (fun _ ↦ 1) (vacuumState 1 2 1)) ≠
      ((spinVal 1 * magnonDispersion 1 2 (fun _ ↦ 1) : ℝ) : ℂ) •
        spinWaveOp 1 2 1 (fun _ ↦ 1) (vacuumState 1 2 1) := by
  classical
  let x0 : Site 1 2 := fun _ ↦ 0
  let x1 : Site 1 2 := fun _ ↦ 1
  have h01 : x0 ≠ x1 := fun h ↦ by
    have := congrFun h 0
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  have hsite_univ : (Finset.univ : Finset (Site 1 2)) = {x0, x1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases : x 0 = 0 ∨ x 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x 0)
    rcases hcases with h | h
    · left; ext j; fin_cases j; exact h
    · right; ext j; fin_cases j; exact h
  have hedge : (latticeGraph 1 2).edgeFinset = {s(x0, x1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton,
        latticeGraph_adj_iff]
      constructor
      · rintro ⟨_, _, huv⟩
        have hu : u = x0 ∨ u = x1 := by
          have := Finset.mem_univ u; rw [hsite_univ] at this; simpa using this
        have hv : v = x0 ∨ v = x1 := by
          have := Finset.mem_univ v; rw [hsite_univ] at this; simpa using this
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
      · intro heq
        refine ⟨0, ?_, ?_⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; ext j; fin_cases j; decide
          · left; ext j; fin_cases j; decide
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h01
          · exact h01.symm
  have hH : heisenbergHam 1 2 1 = heisenbergBondPMOp 1 2 1 x0 x1 := by
    rw [heisenbergHam_eq_heisenbergHamPM, heisenbergHamPM_def, hedge, Finset.sum_singleton]
    rfl
  have hbond : ∀ u v : Site 1 2, u ≠ v →
      heisenbergBondPMOp 1 2 1 u v (spinPlusAt 1 2 1 u (vacuumState 1 2 1)) =
        (spinVal 1 : ℂ) • (spinPlusAt 1 2 1 u (vacuumState 1 2 1) -
          spinPlusAt 1 2 1 v (vacuumState 1 2 1)) := fun u v huv ↦ by
    have hc := congrArg (fun f ↦ f (vacuumState 1 2 1))
      (comm_heisenbergBondPMOp_spinPlusAt (d := 1) (L := 2) (twoS := 1) huv)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, heisenbergBondPMOp_vacuum 1 2 1 huv,
      map_zero, sub_zero] at hc
    have h3u := congrArg (fun f ↦ f (vacuumState 1 2 1))
      (show (spinThreeAt 1 2 1 u).comp (spinPlusAt 1 2 1 v) =
          (spinPlusAt 1 2 1 v).comp (spinThreeAt 1 2 1 u) by
        simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ huv)
    simp only [ContinuousLinearMap.comp_apply] at h3u
    rw [hc, h3u, spinThreeAt_vacuum, spinThreeAt_vacuum, map_smul, map_smul, smul_sub]
    simp [neg_smul, add_comm, sub_eq_add_neg]
  have hstate : spinWaveOp 1 2 1 (fun _ ↦ 1) (vacuumState 1 2 1) =
      spinPlusAt 1 2 1 x0 (vacuumState 1 2 1) - spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) := by
    rw [spinWaveOp_def, sum_apply, hsite_univ, Finset.sum_pair h01]
    simp only [smul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, x0, x1,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_one, mul_zero, zero_div,
      Complex.exp_zero, one_smul, mul_one]
    rw [show (2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ)) = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I, neg_one_smul, sub_eq_add_neg]
  have hLHS : heisenbergHam 1 2 1 (spinWaveOp 1 2 1 (fun _ ↦ 1) (vacuumState 1 2 1)) =
      spinPlusAt 1 2 1 x0 (vacuumState 1 2 1) - spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) := by
    rw [hH, hstate, map_sub, hbond x0 x1 h01, heisenbergBondPMOp_symm 1 2 1 h01,
      hbond x1 x0 h01.symm, spinVal_def]
    simp only [Nat.cast_one, smul_sub]
    rw [show ((1 / 2 : ℝ) : ℂ) • spinPlusAt 1 2 1 x0 (vacuumState 1 2 1) -
          ((1 / 2 : ℝ) : ℂ) • spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) -
        (((1 / 2 : ℝ) : ℂ) • spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) -
          ((1 / 2 : ℝ) : ℂ) • spinPlusAt 1 2 1 x0 (vacuumState 1 2 1)) =
        (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • spinPlusAt 1 2 1 x0 (vacuumState 1 2 1) -
        (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) by
      rw [add_smul, add_smul]; abel]
    norm_num
  have hdisp : spinVal 1 * magnonDispersion 1 2 (fun _ ↦ 1) = 2 := by
    rw [spinVal_def, magnonDispersion_def]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Int.cast_one,
      Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]; norm_num
  intro heq
  rw [hLHS, hdisp, hstate] at heq
  have hval := congrArg (fun v : SpinChainSpace 1 2 1 ↦
      v.ofLp (Function.update (fun _ ↦ (0 : Fin 2)) x0 1)) heq
  have hs0 : spinPlusAt 1 2 1 x0 (vacuumState 1 2 1) =
      configKet (Function.update (fun _ ↦ (0 : Fin 2)) x0 1) := by
    rw [vacuumState_def, spinPlusAt_configKet]
    simp only [Fin.val_zero, Nat.sub_zero, zero_add, Nat.cast_one, mul_one,
      Real.sqrt_one, Complex.ofReal_one, one_smul]
    rfl
  have hs1 : spinPlusAt 1 2 1 x1 (vacuumState 1 2 1) =
      configKet (Function.update (fun _ ↦ (0 : Fin 2)) x1 1) := by
    rw [vacuumState_def, spinPlusAt_configKet]
    simp only [Fin.val_zero, Nat.sub_zero, zero_add, Nat.cast_one, mul_one,
      Real.sqrt_one, Complex.ofReal_one, one_smul]
    rfl
  have hne_cfg : Function.update (fun _ : Site 1 2 ↦ (0 : Fin 2)) x0 1 ≠
      Function.update (fun _ : Site 1 2 ↦ (0 : Fin 2)) x1 1 := fun h ↦ by
    have := congrFun h x0
    rw [Function.update_self, Function.update_of_ne h01] at this
    exact (by decide : (1 : Fin 2) ≠ 0) this
  rw [hs0, hs1] at hval
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    configKet_apply, ↓reduceIte, hne_cfg, sub_zero, mul_one] at hval
  norm_num at hval

end OneSpinWave

end Papers.arxiv_2610_17883
