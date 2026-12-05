module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25807.Defs

/-!
# Pulse Decomposition, Gauge Invariance, and Taylor Expansion of the HS Overlap

Formalization of Section II (pulse decomposition, phase-gauge invariance, and ideal UR$n$
propagator) and Section III.A (Taylor expansion of $U_\epsilon$ in $\tilde P_l$, parity vanishing,
even-power polynomial expansion of $G(\epsilon)$, and equivalence theorem for $a_k = 0$) of:

* Domenico D'Alessandro, Phattharaporn Singkanipa, and Daniel Lidar,
  *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*,
  `arXiv:2604.25807v1` (2026), <https://arxiv.org/abs/2604.25807v1>.

All declarations live strictly inside `namespace Papers.arxiv_2604_25807`.

## Main results

* `singlePulse_add_const`, `seqPropagator_add_const`, `idealPropagator_add_const`,
  `hsInner_add_const`, `hsOverlap_add_const`, `fidelity_add_const`: invariance under uniform
  phase shifts $\varphi_j \mapsto \varphi_j + \theta$.
* `seqPropagator_eq_eff_prod`, `idealPropagator_eq_rot_gammaSum`,
  `idealPropagator_conjTranspose_eq_of_zero`, `fidelity_eq_abs_trace_gammaSum`: telescoping
  propagator decomposition and $U_0^\dagger = (-1)^{n/2} R(\Gamma)$.
* `phaseDiff_urPhase_lt`, `phaseDiff_urPhase_last`, `gammaSum_urPhase`, `urPhi_mul_four_pi`,
  `rotMatrix_gammaSum_urPhase`, `idealPropagator_urPhase`: evaluation of $\Delta_k$, $\Gamma$,
  and $U_0 = (-1)^{n/2} R(n\varphi_2)$ for the UR$n$ phase prescription.
* `seqPropagator_eq_sum_tildeP`, `tildeP_n_eq_idealPropagator`, `tildePTerm_diag_of_even`,
  `tildePTerm_antidiag_of_odd`, `tildeP_diag_of_even`, `tildeP_antidiag_of_odd`,
  `hsInner_tildeP_n_odd_eq_zero`, `hsInner_tildeP_n_self`: expansion of $U_\epsilon$ in
  $\tilde P_l$, parity vanishing of odd-$l$ terms, and normalization $\langle \tilde P_n,
  \tilde P_n \rangle = 2$.
* `hsInner_ideal_seq_eq_poly`, `hsOverlap_eq_poly`, `hsOverlap_zero`, `fidelity_zero`,
  `overlapCoeff_eq_zero_iff_trace_tildeP`: finite polynomial expansion of the Hilbert–Schmidt
  overlap and necessary-and-sufficient binomial characterization of vanishing coefficients $a_k$.

## Source correspondence

* Section II (`sec:setup`, `eq:UE2`, `eq:U01`, `eq:Gamma`, `eq:U_0^dag`, `eq:fidelity2`):
  `seqPropagator_eq_eff_prod`, `idealPropagator_eq_rot_gammaSum`,
  `idealPropagator_conjTranspose_eq_of_zero`, `fidelity_eq_abs_trace_gammaSum`, and `*_add_const`.
* Section II (`eq:Deltak2`, `eq:Deltan`, `eq:U0`): `phaseDiff_urPhase_lt`,
  `phaseDiff_urPhase_last`, `gammaSum_urPhase`, `urPhi_mul_four_pi`,
  `rotMatrix_gammaSum_urPhase`, `idealPropagator_urPhase`.
* Section III.A (`subsec:taylor`, `eq:Startpoi`, `Impooss`, `eq:Startpoi2`, `eq:akFinal`,
  `eq:equivalence`, `eq:cond5`): `seqPropagator_eq_sum_tildeP`, `tildeP_n_eq_idealPropagator`,
  `hsInner_tildeP_n_odd_eq_zero`, `hsInner_tildeP_n_self`, `hsInner_ideal_seq_eq_poly`,
  `hsOverlap_eq_poly`, `hsOverlap_zero`, `fidelity_zero`, `overlapCoeff_eq_zero_iff_trace_tildeP`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex Matrix

/-! ### Phase-gauge invariance under uniform shifts -/

/-- Shifting a single pulse phase by $\theta$ conjugates $U_\epsilon(\varphi)$ by $R(\theta)$. -/
theorem singlePulse_add_const (α β ε φ θ : ℝ) :
    singlePulse α β ε (φ + θ) = rotMatrix θ * singlePulse α β ε φ * rotMatrix (-θ) := by
  rw [singlePulse_eq_conj_rot, show φ + θ = θ + φ by ring, rotMatrix_add,
    show -(θ + φ) = -φ + -θ by ring, rotMatrix_add, singlePulse_eq_conj_rot α β ε φ]
  simp only [mul_assoc]

/-- Shifting all pulse phases by a uniform constant $\theta$ conjugates the $n$-pulse
propagator $U_\epsilon$ by $R(\theta)$. -/
theorem seqPropagator_add_const (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (θ : ℝ) :
    seqPropagator α β ε (fun j ↦ φ j + θ) =
      rotMatrix θ * seqPropagator α β ε φ * rotMatrix (-θ) := by
  induction n with
  | zero =>
    simp only [seqPropagator_zero, mul_one, ← rotMatrix_add, add_neg_cancel, rotMatrix_zero]
  | succ n ih =>
    rw [seqPropagator_succ, seqPropagator_succ, singlePulse_add_const, ih]
    calc rotMatrix θ * singlePulse α β ε (φ (Fin.last n)) * rotMatrix (-θ) *
          (rotMatrix θ * seqPropagator α β ε (fun j ↦ φ j.castSucc) * rotMatrix (-θ))
        = rotMatrix θ * singlePulse α β ε (φ (Fin.last n)) *
            (rotMatrix (-θ) * rotMatrix θ) *
            seqPropagator α β ε (fun j ↦ φ j.castSucc) * rotMatrix (-θ) := by
          simp only [mul_assoc]
      _ = rotMatrix θ * (singlePulse α β ε (φ (Fin.last n)) *
            seqPropagator α β ε (fun j ↦ φ j.castSucc)) * rotMatrix (-θ) := by
          rw [← rotMatrix_add, neg_add_cancel, rotMatrix_zero, mul_one]
          simp only [mul_assoc]

/-- Shifting all pulse phases by a uniform constant $\theta$ conjugates the ideal propagator
$U_0$ by $R(\theta)$. -/
theorem idealPropagator_add_const (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) (θ : ℝ) :
    idealPropagator α β (fun j ↦ φ j + θ) =
      rotMatrix θ * idealPropagator α β φ * rotMatrix (-θ) := by
  rw [idealPropagator_def, idealPropagator_def, seqPropagator_add_const]

private lemma hsInner_conj_rotMatrix (A B : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    hsInner (rotMatrix θ * A * rotMatrix (-θ)) (rotMatrix θ * B * rotMatrix (-θ)) =
      hsInner A B := by
  rw [hsInner_def, hsInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    rotMatrix_conjTranspose, rotMatrix_conjTranspose, neg_neg]
  have hprod :
      rotMatrix θ * (Aᴴ * rotMatrix (-θ)) * (rotMatrix θ * B * rotMatrix (-θ)) =
        rotMatrix θ * (Aᴴ * B) * rotMatrix (-θ) := by
    calc rotMatrix θ * (Aᴴ * rotMatrix (-θ)) * (rotMatrix θ * B * rotMatrix (-θ))
        = rotMatrix θ * Aᴴ * (rotMatrix (-θ) * rotMatrix θ) * B * rotMatrix (-θ) := by
          simp only [mul_assoc]
      _ = rotMatrix θ * (Aᴴ * B) * rotMatrix (-θ) := by
          rw [← rotMatrix_add, neg_add_cancel, rotMatrix_zero, mul_one]
          simp only [mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← mul_assoc, ← rotMatrix_add, neg_add_cancel, rotMatrix_zero,
    one_mul]

/-- The Hilbert–Schmidt inner product $\langle U_0, U_\epsilon \rangle$ is invariant under
uniform phase shifts $\varphi_j \mapsto \varphi_j + \theta$. -/
theorem hsInner_add_const (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (θ : ℝ) :
    hsInner (idealPropagator α β (fun j ↦ φ j + θ))
        (seqPropagator α β ε (fun j ↦ φ j + θ)) =
      hsInner (idealPropagator α β φ) (seqPropagator α β ε φ) := by
  rw [idealPropagator_add_const, seqPropagator_add_const, hsInner_conj_rotMatrix]

/-- The normalized overlap $G(\epsilon)$ is invariant under uniform phase shifts. -/
theorem hsOverlap_add_const (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (θ : ℝ) :
    hsOverlap α β ε (fun j ↦ φ j + θ) = hsOverlap α β ε φ := by
  rw [hsOverlap_def, hsOverlap_def, hsInner_add_const]

/-- The trace fidelity $F(\epsilon)$ is invariant under uniform phase shifts. -/
theorem fidelity_add_const (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ) (θ : ℝ) :
    fidelity α β ε (fun j ↦ φ j + θ) = fidelity α β ε φ := by
  rw [fidelity_def, fidelity_def, hsOverlap_add_const]

/-! ### Telescoping pulse decomposition and $U_0^\dagger$ -/

private lemma seqPropagator_eq_eff_prod_succ (α β ε : ℝ) :
    ∀ (m : ℕ) (φ : Fin (m + 1) → ℝ),
      seqPropagator α β ε φ =
        (List.ofFn fun j : Fin (m + 1) ↦
          rotMatrix (phaseDiff φ j) * singlePulse α β ε 0).reverse.prod * rotMatrix (-φ 0)
  | 0, φ => by
    rw [seqPropagator_succ, seqPropagator_zero, mul_one]
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_singleton, ← hlast, phaseDiff_last, ← singlePulse_eq_conj_rot]
  | m + 1, φ => by
    let φ' : Fin (m + 1) → ℝ := fun j ↦ φ j.castSucc
    have ih := seqPropagator_eq_eff_prod_succ α β ε m φ'
    rw [seqPropagator_succ, ih, singlePulse_eq_conj_rot α β ε (φ (Fin.last (m + 1)))]
    have hrev_lhs :
        (List.ofFn fun j : Fin (m + 2) ↦
            rotMatrix (phaseDiff φ j) * singlePulse α β ε 0).reverse =
          (rotMatrix (phaseDiff φ (Fin.last (m + 1))) * singlePulse α β ε 0) ::
            (rotMatrix (phaseDiff φ (Fin.last m).castSucc) * singlePulse α β ε 0) ::
            (List.ofFn fun j : Fin m ↦
              rotMatrix (phaseDiff φ j.castSucc.castSucc) * singlePulse α β ε 0).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      congr 1
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have hrev_ih :
        (List.ofFn fun j : Fin (m + 1) ↦
            rotMatrix (phaseDiff φ' j) * singlePulse α β ε 0).reverse =
          (rotMatrix (phaseDiff φ' (Fin.last m)) * singlePulse α β ε 0) ::
            (List.ofFn fun j : Fin m ↦
              rotMatrix (phaseDiff φ' j.castSucc) * singlePulse α β ε 0).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    have h_eq_tail :
        (fun j : Fin m ↦ rotMatrix (phaseDiff φ' j.castSucc) * singlePulse α β ε 0) =
          (fun j : Fin m ↦
            rotMatrix (phaseDiff φ j.castSucc.castSucc) * singlePulse α β ε 0) := by
      ext1 j
      have hj1 : (j : ℕ) + 1 < m + 1 := by omega
      have hj2 : (j : ℕ) + 1 < m + 2 := by omega
      have hpd : phaseDiff φ' j.castSucc = phaseDiff φ j.castSucc.castSucc := by
        rw [phaseDiff_lt _ _ hj1, phaseDiff_lt _ _ hj2]
        rfl
      rw [hpd]
    have h_mid :
        rotMatrix (-φ (Fin.last (m + 1))) * rotMatrix (phaseDiff φ' (Fin.last m)) =
          rotMatrix (phaseDiff φ (Fin.last m).castSucc) := by
      rw [← rotMatrix_add, phaseDiff_last,
        phaseDiff_lt φ (Fin.last m).castSucc (by simp)]
      congr 1
      have hidx : (⟨((Fin.last m).castSucc : ℕ) + 1, by simp⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := by
        ext; simp
      rw [hidx]
      simp only [φ']
      ring
    have h0 : φ' 0 = φ 0 := rfl
    rw [hrev_lhs, hrev_ih, h_eq_tail, List.prod_cons, List.prod_cons, List.prod_cons,
      phaseDiff_last φ, h0]
    calc rotMatrix (φ (Fin.last (m + 1))) * singlePulse α β ε 0 *
          rotMatrix (-φ (Fin.last (m + 1))) *
          (rotMatrix (phaseDiff φ' (Fin.last m)) * singlePulse α β ε 0 *
            (List.ofFn fun j : Fin m ↦
              rotMatrix (phaseDiff φ j.castSucc.castSucc) * singlePulse α β ε 0).reverse.prod *
            rotMatrix (-φ 0))
        = rotMatrix (φ (Fin.last (m + 1))) * singlePulse α β ε 0 *
            ((rotMatrix (-φ (Fin.last (m + 1))) * rotMatrix (phaseDiff φ' (Fin.last m))) *
              singlePulse α β ε 0 *
              (List.ofFn fun j : Fin m ↦
                rotMatrix (phaseDiff φ j.castSucc.castSucc) *
                  singlePulse α β ε 0).reverse.prod) *
            rotMatrix (-φ 0) := by
          simp only [mul_assoc]
      _ = rotMatrix (φ (Fin.last (m + 1))) * singlePulse α β ε 0 *
            (rotMatrix (phaseDiff φ (Fin.last m).castSucc) * singlePulse α β ε 0 *
              (List.ofFn fun j : Fin m ↦
                rotMatrix (phaseDiff φ j.castSucc.castSucc) *
                  singlePulse α β ε 0).reverse.prod) *
            rotMatrix (-φ 0) := by
          rw [h_mid]

/-- Telescoping pulse decomposition of $U_\epsilon$ in terms of phase differences
$\Delta_j = \varphi_j - \varphi_{j+1}$. -/
theorem seqPropagator_eq_eff_prod (α β ε : ℝ) {n : ℕ} [NeZero n] (φ : Fin n → ℝ) :
    seqPropagator α β ε φ =
      (List.ofFn fun j : Fin n ↦
        rotMatrix (phaseDiff φ j) * singlePulse α β ε 0).reverse.prod * rotMatrix (-φ 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact seqPropagator_eq_eff_prod_succ α β ε m φ

private lemma seqPropagator_eq_effAngle_prod (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    seqPropagator α β ε φ =
      (List.ofFn fun j : Fin n ↦
        rotMatrix (effAngle α φ j) *
          ((ε : ℂ) • 1 + (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β)).reverse.prod := by
  cases n with
  | zero =>
    simp only [seqPropagator_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil]
  | succ m =>
    have : NeZero (m + 1) := ⟨by omega⟩
    rw [seqPropagator_eq_eff_prod]
    have h0 : φ 0 = 0 := hφ0 (by omega)
    rw [h0, neg_zero, rotMatrix_zero, mul_one]
    refine congrArg (fun f ↦ (List.ofFn f).reverse.prod) (funext fun j ↦ ?_)
    rw [singlePulse_zero_eq, ← mul_assoc, ← rotMatrix_add, effAngle_def]

private lemma even_rot_modY_prod (α β : ℝ) :
    ∀ (m : ℕ) (χ : Fin (2 * m) → ℝ),
      (List.ofFn fun j : Fin (2 * m) ↦ rotMatrix (χ j) * modY α β).reverse.prod =
        ((-1 : ℂ) ^ m) • rotMatrix (-∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * χ j)
  | 0, χ => by
    simp only [Nat.mul_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.sum_empty, neg_zero, rotMatrix_zero, pow_zero, one_smul]
  | m + 1, χ => by
    have hrev :
        (List.ofFn fun j : Fin (2 * (m + 1)) ↦ rotMatrix (χ j) * modY α β).reverse =
          (rotMatrix (χ (Fin.last (2 * m + 1))) * modY α β) ::
            (rotMatrix (χ (Fin.last (2 * m)).castSucc) * modY α β) ::
            (List.ofFn fun j : Fin (2 * m) ↦
              rotMatrix (χ j.castSucc.castSucc) * modY α β).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      congr 1
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      rfl
    have ih := even_rot_modY_prod α β m (fun j ↦ χ j.castSucc.castSucc)
    rw [hrev, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc,
      rot_mul_modY_mul_rot_mul_modY, ih]
    have hsum :
        χ (Fin.last (2 * m + 1)) - χ (Fin.last (2 * m)).castSucc +
            -∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * χ j.castSucc.castSucc =
          -∑ j : Fin (2 * (m + 1)), (-1 : ℝ) ^ (j : ℕ) * χ j := by
      change χ (Fin.last (2 * m + 1)) - χ (Fin.last (2 * m)).castSucc +
          -∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * χ j.castSucc.castSucc =
        -∑ j : Fin (2 * m + 1 + 1), (-1 : ℝ) ^ (j : ℕ) * χ j
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_add, pow_mul, neg_one_sq, one_pow,
        pow_one, one_mul, neg_one_mul]
      ring
    calc (-rotMatrix (χ (Fin.last (2 * m + 1)) - χ (Fin.last (2 * m)).castSucc)) *
          (((-1 : ℂ) ^ m) •
            rotMatrix (-∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * χ j.castSucc.castSucc))
        = (-((-1 : ℂ) ^ m)) •
            (rotMatrix (χ (Fin.last (2 * m + 1)) - χ (Fin.last (2 * m)).castSucc) *
              rotMatrix (-∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * χ j.castSucc.castSucc)) := by
          simp only [neg_mul, Algebra.mul_smul_comm, smul_neg, neg_smul]
      _ = ((-1 : ℂ) ^ (m + 1)) •
            rotMatrix (-∑ j : Fin (2 * (m + 1)), (-1 : ℝ) ^ (j : ℕ) * χ j) := by
          rw [← rotMatrix_add, hsum, pow_succ']
          ring_nf

private lemma sum_neg_one_pow_even (m : ℕ) :
    ∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    change ∑ j : Fin (2 * m + 1 + 1), (-1 : ℝ) ^ (j : ℕ) = 0
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_add, pow_mul, neg_one_sq, one_pow,
      pow_one, one_mul]
    rw [ih]
    ring

private lemma alt_sum_effAngle_even {m : ℕ} (α : ℝ) (φ : Fin (2 * m) → ℝ) :
    ∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * effAngle α φ j = gammaSum φ := by
  simp only [effAngle_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_neg_one_pow_even, zero_mul, add_zero, gammaSum_def]

/-- Ideal propagator formula $U_0 = (-1)^{n/2} R(-\Gamma) R(-\varphi_0)$ for even $n \ge 2$. -/
theorem idealPropagator_eq_rot_gammaSum (α β : ℝ) {n : ℕ} [NeZero n] (hn_even : Even n)
    (φ : Fin n → ℝ) :
    idealPropagator α β φ =
      ((-1 : ℂ) ^ (n / 2)) • rotMatrix (-gammaSum φ) * rotMatrix (-φ 0) := by
  obtain ⟨m, rfl⟩ := hn_even
  rw [idealPropagator_def, seqPropagator_eq_eff_prod]
  have hsingle0 : singlePulse α β 0 0 = rotMatrix (2 * α) * modY α β := by
    rw [singlePulse_zero_eq]
    simp
  have hlist :
      (List.ofFn fun j : Fin (m + m) ↦ rotMatrix (phaseDiff φ j) * singlePulse α β 0 0) =
        (List.ofFn fun j : Fin (m + m) ↦ rotMatrix (effAngle α φ j) * modY α β) := by
    congr 1
    ext1 j
    rw [hsingle0, ← mul_assoc, ← rotMatrix_add, effAngle_def]
  rw [hlist]
  have hm2 : (m + m) / 2 = m := by omega
  have h2m : m + m = 2 * m := by omega
  have hcast :
      (List.ofFn fun j : Fin (m + m) ↦ rotMatrix (effAngle α φ j) * modY α β).reverse.prod =
        ((-1 : ℂ) ^ m) • rotMatrix (-gammaSum φ) := by
    let φ' : Fin (2 * m) → ℝ := fun j ↦ φ (j.cast h2m.symm)
    have hpd : ∀ j : Fin (2 * m), phaseDiff φ' j = phaseDiff φ (j.cast h2m.symm) := by
      intro j
      simp only [φ', phaseDiff_def, Fin.val_cast]
      split_ifs <;> first | omega | rfl
    have heff : ∀ j : Fin (2 * m), effAngle α φ' j = effAngle α φ (j.cast h2m.symm) := by
      intro j
      simp only [effAngle_def, hpd]
    have hgamma : gammaSum φ' = gammaSum φ := by
      rw [gammaSum_def, gammaSum_def]
      refine Finset.sum_equiv (Fin.castOrderIso h2m.symm).toEquiv (by simp) fun j _ ↦ ?_
      simp [hpd]
    calc (List.ofFn fun j : Fin (m + m) ↦
            rotMatrix (effAngle α φ j) * modY α β).reverse.prod
        = (List.ofFn fun j : Fin (2 * m) ↦
            rotMatrix (effAngle α φ' j) * modY α β).reverse.prod := by
          congr 2
          rw [List.ofFn_congr h2m (fun j ↦ rotMatrix (effAngle α φ j) * modY α β)]
          exact congrArg List.ofFn (funext fun j ↦ by rw [heff])
      _ = ((-1 : ℂ) ^ m) •
            rotMatrix (-∑ j : Fin (2 * m), (-1 : ℝ) ^ (j : ℕ) * effAngle α φ' j) :=
          even_rot_modY_prod α β m (effAngle α φ')
      _ = ((-1 : ℂ) ^ m) • rotMatrix (-gammaSum φ) := by
          rw [alt_sum_effAngle_even, hgamma]
  rw [hcast, hm2]

private lemma idealPropagator_eq_rot_gammaSum_of_zero (α β : ℝ) {n : ℕ} (hn_even : Even n)
    (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    idealPropagator α β φ = ((-1 : ℂ) ^ (n / 2)) • rotMatrix (-gammaSum φ) := by
  cases n with
  | zero =>
    simp [idealPropagator_def, gammaSum_def]
  | succ m =>
    have : NeZero (m + 1) := ⟨by omega⟩
    have h0 : φ 0 = 0 := hφ0 (by omega)
    rw [idealPropagator_eq_rot_gammaSum α β hn_even φ, h0, neg_zero, rotMatrix_zero,
      mul_one]

/-- Under the gauge $\varphi_0 = 0$, the adjoint ideal propagator is
$U_0^\dagger = (-1)^{n/2} R(\Gamma)$ for even $n$. -/
theorem idealPropagator_conjTranspose_eq_of_zero (α β : ℝ) {n : ℕ} (hn_even : Even n)
    (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    (idealPropagator α β φ)ᴴ = ((-1 : ℂ) ^ (n / 2)) • rotMatrix (gammaSum φ) := by
  rw [idealPropagator_eq_rot_gammaSum_of_zero α β hn_even φ hφ0, Matrix.conjTranspose_smul,
    rotMatrix_conjTranspose, neg_neg]
  congr 1
  simp

/-- Fidelity formula $F(\epsilon) = \frac{1}{2} |\mathrm{Tr}(R(\Gamma) U_\epsilon)|$
for even $n$ and $\varphi_0 = 0$. -/
theorem fidelity_eq_abs_trace_gammaSum (α β ε : ℝ) {n : ℕ} (hn_even : Even n)
    (φ : Fin n → ℝ) (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    fidelity α β ε φ =
      (1 / 2 : ℝ) * ‖(rotMatrix (gammaSum φ) * seqPropagator α β ε φ).trace‖ := by
  rw [fidelity_def, hsOverlap_def, hsInner_def,
    idealPropagator_conjTranspose_eq_of_zero α β hn_even φ hφ0, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← mul_assoc, norm_mul, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hsgn : ‖(-1 : ℂ) ^ (n / 2)‖ = 1 := by simp
  rw [hhalf, hsgn, mul_one]

/-! ### Phase differences and ideal propagator for the UR$n$ sequence -/

private lemma two_mul_choose_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q * (q + q - 1), by ring⟩
  · exact ⟨(2 * q + 1) * q, by simp only [Nat.add_sub_cancel]; ring⟩

/-- Phase difference $\Delta_j = -\varphi_2 - j \Phi$ for $j + 1 < n$ ($0$-indexed) in the
UR$n$ prescription. -/
theorem phaseDiff_urPhase_lt {n : ℕ} (plus : Bool) (φ₂ : ℝ) (j : Fin n)
    (h : (j : ℕ) + 1 < n) :
    phaseDiff (urPhase n plus φ₂) j = -φ₂ - (j : ℝ) * urPhi n plus := by
  rw [phaseDiff_lt _ _ h, urPhase_def, urPhase_def]
  have hj_diff :
      ((((j : ℕ) + 1) * (j : ℕ) / 2 : ℕ) : ℝ) -
          (((j : ℕ) * ((j : ℕ) - 1) / 2 : ℕ) : ℝ) =
        (j : ℝ) := by
    cases hj : (j : ℕ) with
    | zero => simp
    | succ k =>
      have h1' : (2 : ℝ) * (((k + 1) * k / 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast two_mul_choose_two (k + 1)
      have h2' : (2 : ℝ) * (((k + 1 + 1) * (k + 1) / 2 : ℕ) : ℝ) =
          ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two (k + 1 + 1)
      simp only [Nat.add_sub_cancel]
      push_cast at h1' h2' ⊢
      linarith
  calc ((j : ℝ) * φ₂ + (((j : ℕ) * ((j : ℕ) - 1) / 2 : ℕ) : ℝ) * urPhi n plus) -
        ((((j : ℕ) + 1 : ℕ) : ℝ) * φ₂ +
          ((((j : ℕ) + 1) * ((j : ℕ) + 1 - 1) / 2 : ℕ) : ℝ) * urPhi n plus)
      = ((j : ℝ) - ((j : ℝ) + 1)) * φ₂ -
          (((((j : ℕ) + 1) * (j : ℕ) / 2 : ℕ) : ℝ) -
            (((j : ℕ) * ((j : ℕ) - 1) / 2 : ℕ) : ℝ)) * urPhi n plus := by
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    _ = -φ₂ - (j : ℝ) * urPhi n plus := by
        rw [hj_diff]
        ring

/-- Final phase difference $\Delta_n = \varphi_n = (n-1)\varphi_2 + \frac{(n-1)(n-2)}{2}\Phi$
for the UR$n$ sequence ($0$-indexed with $n = m + 1$). -/
theorem phaseDiff_urPhase_last (m : ℕ) (plus : Bool) (φ₂ : ℝ) :
    phaseDiff (urPhase (m + 1) plus φ₂) (Fin.last m) =
      (m : ℝ) * φ₂ + ((m * (m - 1) / 2 : ℕ) : ℝ) * urPhi (m + 1) plus := by
  rw [phaseDiff_last, urPhase_def, Fin.val_last]

private lemma sum_neg_one_pow_mul_coe_even (p : ℕ) :
    ∑ j : Fin (2 * p), (-1 : ℝ) ^ (j : ℕ) * (j : ℝ) = -(p : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    change ∑ j : Fin (2 * p + 1 + 1), (-1 : ℝ) ^ (j : ℕ) * (j : ℝ) = -((p + 1 : ℕ) : ℝ)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_add, pow_mul, neg_one_sq, one_pow,
      pow_one, one_mul]
    rw [ih]
    push_cast
    ring

/-- Evaluation of the alternating sum $\Gamma = -n\varphi_2 - \frac{n(n-2)}{2}\Phi$
for the UR$n$ phase prescription with even $n \ge 2$. -/
theorem gammaSum_urPhase {n : ℕ} (plus : Bool) (φ₂ : ℝ) (hn_even : Even n) (hn : 2 ≤ n) :
    gammaSum (urPhase n plus φ₂) =
      -(n : ℝ) * φ₂ - ((n * (n - 2) / 2 : ℕ) : ℝ) * urPhi n plus := by
  obtain ⟨r, rfl⟩ := hn_even
  obtain ⟨p, hp⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  subst hp
  have hlen : p + 1 + (p + 1) = 2 * p + 2 := by omega
  have hcast : ∀ m (f : Fin m → ℝ) (hm : m = 2 * p + 2),
      ∑ j : Fin m, f j = ∑ j : Fin (2 * p + 2), f (j.cast hm.symm) := by
    intro m f hm
    subst hm
    rfl
  rw [gammaSum_def, hcast _ _ hlen, Fin.sum_univ_castSucc]
  have hlt : ∀ j : Fin (2 * p + 1),
      phaseDiff (urPhase (p + 1 + (p + 1)) plus φ₂) (j.castSucc.cast hlen.symm) =
        -φ₂ - (j : ℝ) * urPhi (p + 1 + (p + 1)) plus := by
    intro j
    rw [phaseDiff_urPhase_lt plus φ₂ _ (by simp [hlen]; omega)]
    simp
  have hlast :
      phaseDiff (urPhase (p + 1 + (p + 1)) plus φ₂) ((Fin.last (2 * p + 1)).cast hlen.symm) =
        ((2 * p + 1 : ℕ) : ℝ) * φ₂ +
          (((2 * p + 1) * (2 * p) / 2 : ℕ) : ℝ) * urPhi (p + 1 + (p + 1)) plus := by
    rw [phaseDiff_def]
    split_ifs with h
    · exfalso; simp at h; omega
    · rw [sub_zero, urPhase_def, Fin.val_cast, Fin.val_last, Nat.add_sub_cancel]
  simp_rw [Fin.val_cast, Fin.val_castSucc, hlt, Fin.val_last, hlast]
  have hsum_main :
      ∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ) * (-φ₂ - (j : ℝ) * urPhi (p + 1 + (p + 1)) plus) =
        -φ₂ - (p : ℝ) * urPhi (p + 1 + (p + 1)) plus := by
    have hsplit1 :
        ∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ) *
            (-φ₂ - (j : ℝ) * urPhi (p + 1 + (p + 1)) plus) =
          (∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ)) * (-φ₂) -
            (∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ) * (j : ℝ)) *
              urPhi (p + 1 + (p + 1)) plus := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    have hs1 : ∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ) = 1 := by
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc, sum_neg_one_pow_even, zero_add]
      simp [pow_mul]
    have hs2 : ∑ j : Fin (2 * p + 1), (-1 : ℝ) ^ (j : ℕ) * (j : ℝ) = (p : ℝ) := by
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc, sum_neg_one_pow_mul_coe_even]
      simp [pow_mul]
      ring
    rw [hsplit1, hs1, hs2]
    ring
  have hnat1 : (2 * p + 1) * (2 * p) / 2 = (2 * p + 1) * p := by
    rw [show (2 * p + 1) * (2 * p) = 2 * ((2 * p + 1) * p) by ring, Nat.mul_div_right _ (by omega)]
  have hnat2 : (p + 1 + (p + 1)) * (p + 1 + (p + 1) - 2) / 2 = (2 * p + 2) * p := by
    rw [show p + 1 + (p + 1) - 2 = 2 * p by omega,
      show (p + 1 + (p + 1)) * (2 * p) = 2 * ((2 * p + 2) * p) by ring,
      Nat.mul_div_right _ (by omega)]
  have hsgn : (-1 : ℝ) ^ (2 * p + 1) = -1 := by
    simp [pow_add, pow_mul]
  rw [hsum_main, hnat1, hnat2, hsgn]
  push_cast
  ring

/-- For even $n \ge 4$ and the UR$n$ phase parameter $\Phi$, $\frac{n(n-2)}{2}\Phi$ is an
integer multiple of $4\pi$. -/
theorem urPhi_mul_four_pi {n : ℕ} (plus : Bool) (hn_even : Even n) (hn : 4 ≤ n) :
    ∃ k : ℤ, ((n * (n - 2) / 2 : ℕ) : ℝ) * urPhi n plus = (k : ℝ) * (4 * Real.pi) := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hm : 1 ≤ m := by omega
    have hmR : (m : ℝ) ≠ 0 := by positivity
    have hnat : 4 * m * (4 * m - 2) / 2 = 4 * m * (2 * m - 1) := by
      rcases m with _ | m
      · omega
      · rw [show 4 * (m + 1) - 2 = 2 * (2 * m + 1) by omega,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 4 * (m + 1) * (2 * (2 * m + 1)) = 2 * (4 * (m + 1) * (2 * m + 1)) by ring,
          Nat.mul_div_right _ (by omega)]
    refine ⟨(if plus then (1 : ℤ) else -1) * ((2 * m - 1 : ℕ) : ℤ), ?_⟩
    rw [hnat, urPhi_four_mul]
    push_cast
    field_simp
  · have hmod : ∃ m : ℕ, n = 4 * m + 2 := by
      refine ⟨n / 4, ?_⟩
      rcases hn_even with ⟨r, rfl⟩
      omega
    obtain ⟨m, rfl⟩ := hmod
    have hnat : (4 * m + 2) * (4 * m + 2 - 2) / 2 = (2 * m + 1) * (4 * m) := by
      rw [show 4 * m + 2 - 2 = 4 * m by omega,
        show (4 * m + 2) * (4 * m) = 2 * ((2 * m + 1) * (4 * m)) by ring,
        Nat.mul_div_right _ (by omega)]
    refine ⟨(if plus then (1 : ℤ) else -1) * ((2 * m * m : ℕ) : ℤ), ?_⟩
    rw [hnat, urPhi_four_mul_add_two]
    have hden : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- $R(\Gamma) = R(-n\varphi_2)$ for the UR$n$ sequence with even $n \ge 4$. -/
theorem rotMatrix_gammaSum_urPhase {n : ℕ} (plus : Bool) (φ₂ : ℝ) (hn_even : Even n)
    (hn : 4 ≤ n) :
    rotMatrix (gammaSum (urPhase n plus φ₂)) = rotMatrix (-(n : ℝ) * φ₂) := by
  obtain ⟨k, hk⟩ := urPhi_mul_four_pi plus hn_even hn
  rw [gammaSum_urPhase plus φ₂ hn_even (by omega), hk, sub_eq_add_neg, ← neg_mul,
    ← Int.cast_neg, rotMatrix_add_four_pi_mul_int]

/-- Ideal propagator $U_0 = (-1)^{n/2} R(n\varphi_2)$ for the UR$n$ sequence with even
$n \ge 4$. -/
theorem idealPropagator_urPhase (α β : ℝ) {n : ℕ} (plus : Bool) (φ₂ : ℝ) (hn_even : Even n)
    (hn : 4 ≤ n) :
    idealPropagator α β (urPhase n plus φ₂) =
      ((-1 : ℂ) ^ (n / 2)) • rotMatrix ((n : ℝ) * φ₂) := by
  have : NeZero n := ⟨by omega⟩
  rw [idealPropagator_eq_rot_gammaSum α β hn_even (urPhase n plus φ₂), urPhase_zero, neg_zero,
    rotMatrix_zero, mul_one, ← rotMatrix_conjTranspose,
    rotMatrix_gammaSum_urPhase plus φ₂ hn_even hn, rotMatrix_conjTranspose, neg_mul, neg_neg]

/-! ### Taylor expansion in $\tilde P_l$, parity vanishing, and equivalence theorem -/

private lemma prod_add_smul_aux (c₀ c₁ : ℂ) :
    ∀ (n : ℕ) (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (List.ofFn fun j : Fin n ↦ c₀ • A j + c₁ • B j).reverse.prod =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (c₀ ^ (n - S.card) * c₁ ^ S.card) •
            (List.ofFn fun j : Fin n ↦ if j ∈ S then B j else A j).reverse.prod
  | 0, A, B => by
    simp
  | n + 1, A, B => by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons,
      prod_add_smul_aux c₀ c₁ n (fun j ↦ A j.castSucc) (fun j ↦ B j.castSucc),
      add_mul, Finset.mul_sum, Finset.mul_sum]
    let U : Finset (Fin (n + 1)) := (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb
    have hlastU : Fin.last n ∉ U := by
      simp [U]
    have hU : insert (Fin.last n) U = Finset.univ := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [U]
      · intro j
        simp [U]
    have hsplit :
        (Finset.univ : Finset (Fin (n + 1))).powerset =
          U.powerset ∪ U.powerset.image (insert (Fin.last n)) := by
      rw [← hU, Finset.powerset_insert]
    have hdisj : Disjoint U.powerset (U.powerset.image (insert (Fin.last n))) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rcases Finset.mem_image.mp hS2 with ⟨S0, _, rfl⟩
      exact hlastU (hS1 (Finset.mem_insert_self _ _))
    have hmap :
        U.powerset =
          (Finset.univ : Finset (Fin n)).powerset.image (Finset.map Fin.castSuccEmb) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_image, U]
      constructor
      · intro hSU
        refine ⟨Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ S),
          Finset.subset_univ _, ?_⟩
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false, exists_false, false_iff]
          intro hlastS
          exact hlastU (hSU hlastS)
        · intro j
          simp [Fin.castSucc_inj]
      · rintro ⟨S0, _, rfl⟩ x hx
        rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hinj : ∀ S1 ∈ U.powerset, ∀ S2 ∈ U.powerset,
        insert (Fin.last n) S1 = insert (Fin.last n) S2 → S1 = S2 := by
      intro S1 hS1 S2 hS2 heq
      rw [Finset.mem_powerset] at hS1 hS2
      have h1 : Fin.last n ∉ S1 := fun h ↦ hlastU (hS1 h)
      have h2 : Fin.last n ∉ S2 := fun h ↦ hlastU (hS2 h)
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert] at hx
      by_cases hxn : x = Fin.last n
      · subst hxn; exact iff_of_false h1 h2
      · simpa [hxn] using hx
    have hinj_map : ∀ S1 ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∀ S2 ∈ (Finset.univ : Finset (Fin n)).powerset,
        S1.map Fin.castSuccEmb = S2.map Fin.castSuccEmb → S1 = S2 := by
      intro S1 _ S2 _ heq
      ext x
      have hx := Finset.ext_iff.mp heq x.castSucc
      simpa [Fin.castSucc_inj] using hx
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, hmap,
      Finset.sum_image hinj_map, Finset.sum_image hinj_map]
    congr 1
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcard : (S.map Fin.castSuccEmb).card = S.card := Finset.card_map _
      have hle : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      have hexp : n + 1 - S.card = (n - S.card) + 1 := by omega
      have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by simp
      have hprod :
          (List.ofFn fun j : Fin (n + 1) ↦
              if j ∈ S.map Fin.castSuccEmb then B j else A j).reverse.prod =
            A (Fin.last n) *
              (List.ofFn fun j : Fin n ↦
                if j ∈ S then B j.castSucc else A j.castSucc).reverse.prod := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        congr 3
        ext1 j
        simp
      rw [hcard, hexp, pow_succ', hprod, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      ring
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by simp
      have hcard : (insert (Fin.last n) (S.map Fin.castSuccEmb)).card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
      have hexp : n + 1 - (S.card + 1) = n - S.card := by omega
      have hmem : Fin.last n ∈ insert (Fin.last n) (S.map Fin.castSuccEmb) :=
        Finset.mem_insert_self _ _
      have hprod :
          (List.ofFn fun j : Fin (n + 1) ↦
              if j ∈ insert (Fin.last n) (S.map Fin.castSuccEmb) then B j
              else A j).reverse.prod =
            B (Fin.last n) *
              (List.ofFn fun j : Fin n ↦
                if j ∈ S then B j.castSucc else A j.castSucc).reverse.prod := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.prod_cons, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem))]
        congr 3
        ext1 j
        simp [Fin.castSucc_ne_last]
      rw [hcard, hexp, pow_succ', hprod, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      ring

/-- Expansion of the $n$-pulse propagator $U_\epsilon$ as a finite sum over $\tilde P_l$ when
$\varphi_0 = 0$. -/
theorem seqPropagator_eq_sum_tildeP (α β ε : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    seqPropagator α β ε φ =
      ∑ l ∈ Finset.range (n + 1),
        ((ε : ℂ) ^ (n - l) * (Real.sqrt (1 - ε ^ 2) : ℂ) ^ l) • tildeP α β φ l := by
  rw [seqPropagator_eq_effAngle_prod α β ε φ hφ0]
  have hmul :
      (List.ofFn fun j : Fin n ↦
          rotMatrix (effAngle α φ j) *
            ((ε : ℂ) • 1 + (Real.sqrt (1 - ε ^ 2) : ℂ) • modY α β)).reverse.prod =
        (List.ofFn fun j : Fin n ↦
          (ε : ℂ) • rotMatrix (effAngle α φ j) +
            (Real.sqrt (1 - ε ^ 2) : ℂ) •
              (rotMatrix (effAngle α φ j) * modY α β)).reverse.prod := by
    refine congrArg (fun f ↦ (List.ofFn f).reverse.prod) (funext fun j ↦ ?_)
    rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul]
  rw [hmul, prod_add_smul_aux]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset, S.card ∈ Finset.range (n + 1) := by
    intro S _
    rw [Finset.mem_range]
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tildeP_def, Finset.powersetCard_eq_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_filter] at hS
  rw [hS.2, tildePTerm_def]

/-- Under $\varphi_0 = 0$, the top Taylor term $\tilde P_n$ equals the ideal propagator $U_0$. -/
theorem tildeP_n_eq_idealPropagator (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) :
    tildeP α β φ n = idealPropagator α β φ := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [tildeP_def, hpc, Finset.sum_singleton, tildePTerm_def,
    idealPropagator_def, seqPropagator_eq_effAngle_prod α β 0 φ hφ0]
  refine congrArg (fun f ↦ (List.ofFn f).reverse.prod) (funext fun j ↦ ?_)
  simp

private lemma isDiag_mul_isDiag {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 0 1 = 0 ∧ A 1 0 = 0) (hB : B 0 1 = 0 ∧ B 1 0 = 0) :
    (A * B) 0 1 = 0 ∧ (A * B) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

private lemma isDiag_mul_isAntidiag {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 0 1 = 0 ∧ A 1 0 = 0) (hB : B 0 0 = 0 ∧ B 1 1 = 0) :
    (A * B) 0 0 = 0 ∧ (A * B) 1 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

private lemma isAntidiag_mul_isDiag {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 0 0 = 0 ∧ A 1 1 = 0) (hB : B 0 1 = 0 ∧ B 1 0 = 0) :
    (A * B) 0 0 = 0 ∧ (A * B) 1 1 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

private lemma isAntidiag_mul_isAntidiag {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A 0 0 = 0 ∧ A 1 1 = 0) (hB : B 0 0 = 0 ∧ B 1 1 = 0) :
    (A * B) 0 1 = 0 ∧ (A * B) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]

private lemma rotMatrix_isDiag (θ : ℝ) :
    rotMatrix θ 0 1 = 0 ∧ rotMatrix θ 1 0 = 0 :=
  ⟨rotMatrix_apply_zero_one θ, rotMatrix_apply_one_zero θ⟩

private lemma rotMatrix_mul_modY_isAntidiag (α β θ : ℝ) :
    (rotMatrix θ * modY α β) 0 0 = 0 ∧ (rotMatrix θ * modY α β) 1 1 = 0 :=
  isDiag_mul_isAntidiag (rotMatrix_isDiag θ) ⟨modY_apply_zero_zero α β, modY_apply_one_one α β⟩

private lemma tildePTerm_parity_aux (α β : ℝ) :
    ∀ {n : ℕ} (χ : Fin n → ℝ) (S : Finset (Fin n)),
      let M := (List.ofFn fun j : Fin n ↦
        if j ∈ S then rotMatrix (χ j) * modY α β else rotMatrix (χ j)).reverse.prod
      (Even S.card → M 0 1 = 0 ∧ M 1 0 = 0) ∧ (Odd S.card → M 0 0 = 0 ∧ M 1 1 = 0)
  | 0, χ, S => by
    have hS0 : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, and_self, implies_true, hS0, Nat.not_odd_zero,
      IsEmpty.forall_iff]
  | n + 1, χ, S => by
    let S' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ S)
    have hih := tildePTerm_parity_aux α β (fun j ↦ χ j.castSucc) S'
    have hprod_tail :
        (List.ofFn fun j : Fin (n + 1) ↦
            if j ∈ S then rotMatrix (χ j) * modY α β else rotMatrix (χ j)).reverse.prod =
          (if Fin.last n ∈ S then rotMatrix (χ (Fin.last n)) * modY α β
            else rotMatrix (χ (Fin.last n))) *
            (List.ofFn fun j : Fin n ↦
              if j ∈ S' then rotMatrix (χ j.castSucc) * modY α β
              else rotMatrix (χ j.castSucc)).reverse.prod := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      congr 3
      ext1 j
      simp [S']
    have himg : S'.image Fin.castSucc = S.filter (fun x : Fin (n + 1) ↦ x ≠ Fin.last n) := by
      ext x
      refine Fin.lastCases ?_ ?_ x
      · simp
      · intro j
        simp [S', Fin.castSucc_inj, Fin.castSucc_ne_last]
    have hnot : Fin.last n ∉ S'.image Fin.castSucc := by simp
    have hcard_img : (S'.image Fin.castSucc).card = S'.card :=
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)
    by_cases hlast : Fin.last n ∈ S
    · have hS_eq : S = insert (Fin.last n) (S'.image Fin.castSucc) := by
        rw [himg]
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, ne_eq]
        constructor
        · intro hx
          by_cases hxn : x = Fin.last n
          · exact Or.inl hxn
          · exact Or.inr ⟨hx, hxn⟩
        · rintro (rfl | ⟨hx, _⟩)
          · exact hlast
          · exact hx
      have hcard : S.card = S'.card + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem hnot, hcard_img]
      have hleft := rotMatrix_mul_modY_isAntidiag α β (χ (Fin.last n))
      rw [hprod_tail, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlast)), hcard]
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · exact isAntidiag_mul_isAntidiag hleft
          (hih.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)))
      · exact isAntidiag_mul_isDiag hleft
          (hih.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)))
    · have hS_eq : S = S'.image Fin.castSucc := by
        rw [himg]
        ext x
        simp only [Finset.mem_filter, ne_eq, iff_self_and]
        intro hx hxn
        subst hxn
        exact hlast hx
      have hcard : S.card = S'.card := by rw [hS_eq, hcard_img]
      have hleft := rotMatrix_isDiag (χ (Fin.last n))
      rw [hprod_tail, ite_eq_right_iff.mpr (fun h ↦ False.elim (hlast h)), hcard]
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · exact isDiag_mul_isDiag hleft (hih.1 hev)
      · exact isDiag_mul_isAntidiag hleft (hih.2 hodd)

/-- Any summand of $\tilde P_l$ with an even number of $Y$ factors is diagonal. -/
theorem tildePTerm_diag_of_even (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) {S : Finset (Fin n)}
    (hS : Even S.card) :
    tildePTerm α β φ S 0 1 = 0 ∧ tildePTerm α β φ S 1 0 = 0 := by
  rw [tildePTerm_def]
  exact (tildePTerm_parity_aux α β (effAngle α φ) S).1 hS

/-- Any summand of $\tilde P_l$ with an odd number of $Y$ factors is antidiagonal. -/
theorem tildePTerm_antidiag_of_odd (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) {S : Finset (Fin n)}
    (hS : Odd S.card) :
    tildePTerm α β φ S 0 0 = 0 ∧ tildePTerm α β φ S 1 1 = 0 := by
  rw [tildePTerm_def]
  exact (tildePTerm_parity_aux α β (effAngle α φ) S).2 hS

/-- For even $l$, $\tilde P_l$ is diagonal. -/
theorem tildeP_diag_of_even (α β : ℝ) {n l : ℕ} (φ : Fin n → ℝ) (hl : Even l) :
    tildeP α β φ l 0 1 = 0 ∧ tildeP α β φ l 1 0 = 0 := by
  rw [tildeP_def]
  simp only [Matrix.sum_apply]
  constructor <;> apply Finset.sum_eq_zero <;> intro S hS <;>
    rw [Finset.mem_powersetCard] at hS
  · exact (tildePTerm_diag_of_even α β φ (hS.2.symm ▸ hl)).1
  · exact (tildePTerm_diag_of_even α β φ (hS.2.symm ▸ hl)).2

/-- For odd $l$, $\tilde P_l$ is antidiagonal. -/
theorem tildeP_antidiag_of_odd (α β : ℝ) {n l : ℕ} (φ : Fin n → ℝ) (hl : Odd l) :
    tildeP α β φ l 0 0 = 0 ∧ tildeP α β φ l 1 1 = 0 := by
  rw [tildeP_def]
  simp only [Matrix.sum_apply]
  constructor <;> apply Finset.sum_eq_zero <;> intro S hS <;>
    rw [Finset.mem_powersetCard] at hS
  · exact (tildePTerm_antidiag_of_odd α β φ (hS.2.symm ▸ hl)).1
  · exact (tildePTerm_antidiag_of_odd α β φ (hS.2.symm ▸ hl)).2

/-- Odd-$l$ contributions to $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_l)$ vanish when $n$ is
even. -/
theorem hsInner_tildeP_n_odd_eq_zero (α β : ℝ) {n l : ℕ} (φ : Fin n → ℝ)
    (hn_even : Even n) (hl_odd : Odd l) :
    hsInner (tildeP α β φ n) (tildeP α β φ l) = 0 := by
  have hdiag := tildeP_diag_of_even α β φ hn_even
  have hanti := tildeP_antidiag_of_odd α β φ hl_odd
  rw [hsInner_def, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    hdiag.1, hdiag.2, hanti.1, hanti.2]

/-- Each `tildePTerm` lies in $\mathrm{SU}(2)$. -/
private lemma tildePTerm_mem_specialUnitaryGroup (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (S : Finset (Fin n)) :
    tildePTerm α β φ S ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [tildePTerm_def]
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_reverse, List.mem_ofFn] at hM
  rcases hM with ⟨j, rfl⟩
  split_ifs
  · exact Submonoid.mul_mem _
      (rotMatrix_mem_specialUnitaryGroup (effAngle α φ j))
      (modY_mem_specialUnitaryGroup α β)
  · exact rotMatrix_mem_specialUnitaryGroup (effAngle α φ j)

/-- Normalization identity $\langle \tilde P_n, \tilde P_n \rangle = 2$. -/
theorem hsInner_tildeP_n_self (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    hsInner (tildeP α β φ n) (tildeP α β φ n) = 2 := by
  have hpc : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  have hP : tildeP α β φ n = tildePTerm α β φ Finset.univ := by
    rw [tildeP_def, hpc, Finset.sum_singleton]
  have hmem := tildePTerm_mem_specialUnitaryGroup α β φ Finset.univ
  rw [← hP, Matrix.mem_specialUnitaryGroup_iff] at hmem
  have hmul : (tildeP α β φ n)ᴴ * tildeP α β φ n = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hmem.1
  rw [hsInner_def, hmul, Matrix.trace_one, Fintype.card_fin]
  norm_num

private lemma sum_range_even_drop_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hodd : ∀ l : ℕ, Odd l → f l = 0) :
    ∀ m : ℕ, ∑ l ∈ Finset.range (2 * m + 1), f l = ∑ r ∈ Finset.range (m + 1), f (2 * r)
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_range_even_drop_odd f hodd m,
      hodd (2 * m + 1) ⟨m, by omega⟩, add_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      Finset.sum_range_succ (n := m + 1)]

private lemma hsInner_add_smul_right (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Finset ℕ) (c : ℕ → ℂ) (B : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    hsInner A (∑ l ∈ s, c l • B l) = ∑ l ∈ s, c l * hsInner A (B l) := by
  simp only [hsInner_def, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

/-- Finite even-power polynomial expansion of the unnormalized Hilbert–Schmidt overlap
$\mathrm{Tr}(U_0^\dagger U_\epsilon) = \sum_{k=0}^{n/2} a_k \epsilon^{2k}$. -/
theorem hsInner_ideal_seq_eq_poly (α β ε : ℝ) {n : ℕ} (hn_even : Even n) (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) (hε : |ε| ≤ 1) :
    hsInner (idealPropagator α β φ) (seqPropagator α β ε φ) =
      ∑ k ∈ Finset.range (n / 2 + 1), overlapCoeff α β φ k * (ε : ℂ) ^ (2 * k) := by
  obtain ⟨m, rfl⟩ := hn_even
  have hdiv : (m + m) / 2 = m := by omega
  rw [tildeP_n_eq_idealPropagator α β φ hφ0 |>.symm,
    seqPropagator_eq_sum_tildeP α β ε φ hφ0, hsInner_add_smul_right, hdiv]
  have hodd : ∀ l : ℕ, Odd l →
      ((ε : ℂ) ^ (m + m - l) * (Real.sqrt (1 - ε ^ 2) : ℂ) ^ l) *
        hsInner (tildeP α β φ (m + m)) (tildeP α β φ l) = 0 := by
    intro l hl
    rw [hsInner_tildeP_n_odd_eq_zero α β φ ⟨m, rfl⟩ hl, mul_zero]
  rw [show m + m + 1 = 2 * m + 1 by omega, sum_range_even_drop_odd _ hodd m,
    ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hsq_pos : 0 ≤ 1 - ε ^ 2 := by nlinarith [abs_le.mp hε]
  have hsqrt_sq : (Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2 = (-(ε : ℂ) ^ 2) + (1 : ℂ) := by
    have h1 : Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt hsq_pos
    have h2 : (Real.sqrt (1 - ε ^ 2) : ℂ) ^ 2 = ((1 - ε ^ 2 : ℝ) : ℂ) := by exact_mod_cast h1
    rw [h2]
    push_cast
    ring
  have hstep :
      ∑ s ∈ Finset.range (m + 1),
          ((ε : ℂ) ^ (m + m - 2 * (m - s)) *
              (Real.sqrt (1 - ε ^ 2) : ℂ) ^ (2 * (m - s))) *
            hsInner (tildeP α β φ (m + m)) (tildeP α β φ (2 * (m - s))) =
        ∑ s ∈ Finset.range (m + 1),
          ∑ t ∈ Finset.range (m - s + 1),
            (Nat.choose (m - s) t : ℂ) * (-1 : ℂ) ^ t *
              hsInner (tildeP α β φ (m + m)) (tildeP α β φ (m + m - 2 * s)) *
              (ε : ℂ) ^ (2 * (s + t)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hpow : m + m - 2 * (m - s) = 2 * s := by omega
    have hidx : m + m - 2 * s = 2 * (m - s) := by omega
    rw [hpow, pow_mul (Real.sqrt (1 - ε ^ 2) : ℂ) 2 (m - s), hsqrt_sq,
      add_pow (-(ε : ℂ) ^ 2) (1 : ℂ) (m - s), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_add, pow_add, hidx]
    ring
  rw [hstep]
  let S1 : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma (fun s ↦ Finset.range (m - s + 1))
  let S2 : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (m + 1)).sigma (fun k ↦ Finset.range (k + 1))
  rw [Finset.sum_sigma']
  have hbij :
      ∑ p ∈ S1,
          (Nat.choose (m - p.1) p.2 : ℂ) * (-1 : ℂ) ^ p.2 *
            hsInner (tildeP α β φ (m + m)) (tildeP α β φ (m + m - 2 * p.1)) *
            (ε : ℂ) ^ (2 * (p.1 + p.2)) =
        ∑ q ∈ S2,
          (Nat.choose (m - q.2) (q.1 - q.2) : ℂ) * (-1 : ℂ) ^ (q.1 - q.2) *
            hsInner (tildeP α β φ (m + m)) (tildeP α β φ (m + m - 2 * q.2)) *
            (ε : ℂ) ^ (2 * q.1) := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S1, S2, Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p1 hp1 p2 hp2 heq
      rcases p1 with ⟨s1, t1⟩
      rcases p2 with ⟨s2, t2⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hsum, rfl⟩
      have ht : t1 = t2 := by omega
      subst ht
      rfl
    · intro q hq
      rcases q with ⟨k, s⟩
      simp only [S2, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨s, k - s⟩, ?_, ?_⟩
      · simp only [S1, Finset.mem_sigma, Finset.mem_range]
        omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        simp
        omega
    · intro p hp
      simp
  rw [hbij]
  dsimp only [S2]
  rw [← Finset.sum_sigma' (f := fun k s ↦
    (Nat.choose (m - s) (k - s) : ℂ) * (-1 : ℂ) ^ (k - s) *
      hsInner (tildeP α β φ (m + m)) (tildeP α β φ (m + m - 2 * s)) *
      (ε : ℂ) ^ (2 * k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, overlapCoeff_def, hdiv]

/-- Finite even-power polynomial expansion of the normalized Hilbert–Schmidt overlap
$G(\epsilon) = \frac{1}{2} \sum_{k=0}^{n/2} a_k \epsilon^{2k}$. -/
theorem hsOverlap_eq_poly (α β ε : ℝ) {n : ℕ} (hn_even : Even n) (φ : Fin n → ℝ)
    (hφ0 : ∀ h : 0 < n, φ ⟨0, h⟩ = 0) (hε : |ε| ≤ 1) :
    hsOverlap α β ε φ =
      (1 / 2 : ℂ) *
        ∑ k ∈ Finset.range (n / 2 + 1), overlapCoeff α β φ k * (ε : ℂ) ^ (2 * k) := by
  rw [hsOverlap_def, hsInner_ideal_seq_eq_poly α β ε hn_even φ hφ0 hε]

/-- Value of $G(0) = 1$ at zero pulse error. -/
theorem hsOverlap_zero (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    hsOverlap α β 0 φ = 1 := by
  rw [hsOverlap_def, idealPropagator_def, hsInner_def]
  have hmem := seqPropagator_mem_specialUnitaryGroup α β 0 φ (by norm_num)
  rw [Matrix.mem_specialUnitaryGroup_iff] at hmem
  have hmul : (seqPropagator α β 0 φ)ᴴ * seqPropagator α β 0 φ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hmem.1
  rw [hmul, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Value of $F(0) = 1$ at zero pulse error. -/
theorem fidelity_zero (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ) :
    fidelity α β 0 φ = 1 := by
  rw [fidelity_def, hsOverlap_zero, norm_one]

/-- Necessary and sufficient condition for the cancellation of the coefficients
$a_1, \dots, a_{k_{\max}}$: they vanish if and only if
$\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n - 2k}) = 2\binom{n/2}{k}$ for all
$0 \le k \le k_{\max}$. -/
theorem overlapCoeff_eq_zero_iff_trace_tildeP (α β : ℝ) {n : ℕ} (φ : Fin n → ℝ)
    (k_max : ℕ) (hk2 : k_max ≤ n / 2) :
    (∀ k ∈ Finset.Icc 1 k_max, overlapCoeff α β φ k = 0) ↔
      (∀ k ∈ Finset.Icc 0 k_max,
        hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * k)) =
          2 * (Nat.choose (n / 2) k : ℂ)) := by
  set b := n / 2
  have hind :
      ∀ m ≤ b,
        (∀ k ∈ Finset.Icc 1 m, overlapCoeff α β φ k = 0) ↔
          (∀ k ∈ Finset.Icc 0 m,
            hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * k)) =
              2 * (Nat.choose b k : ℂ)) := by
    intro m hm
    induction m with
    | zero =>
      constructor
      · intro _ k hk
        rw [Finset.mem_Icc] at hk
        obtain rfl : k = 0 := by omega
        simp [hsInner_tildeP_n_self]
      · intro _ k hk
        rw [Finset.mem_Icc] at hk
        omega
    | succ m ih =>
      have ih' := ih (by omega)
      have hsucc : ∀ (k : ℕ), k ∈ Finset.Icc 1 (m + 1) ↔ k ∈ Finset.Icc 1 m ∨ k = m + 1 := by
        intro k
        simp only [Finset.mem_Icc]
        omega
      have hsucc0 : ∀ (k : ℕ), k ∈ Finset.Icc 0 (m + 1) ↔ k ∈ Finset.Icc 0 m ∨ k = m + 1 := by
        intro k
        simp only [Finset.mem_Icc]
        omega
      have hbin :
          ∑ s ∈ Finset.range (m + 1),
              (-1 : ℂ) ^ (m + 1 - s) * (Nat.choose (m + 1) s : ℂ) = -1 := by
        have h0 : (1 + (-1 : ℂ)) ^ (m + 1) = 0 := by simp
        rw [add_pow (1 : ℂ) (-1 : ℂ) (m + 1), Finset.sum_range_succ] at h0
        simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
          mul_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hstep :
          (∀ s ∈ Finset.Icc 0 m,
              hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) =
                2 * (Nat.choose b s : ℂ)) →
            (overlapCoeff α β φ (m + 1) = 0 ↔
              hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * (m + 1))) =
                2 * (Nat.choose b (m + 1) : ℂ)) := by
        intro hprev
        rw [overlapCoeff_def, Finset.sum_range_succ]
        have hdiag :
            (Nat.choose (b - (m + 1)) (m + 1 - (m + 1)) : ℂ) * (-1 : ℂ) ^ (m + 1 - (m + 1)) *
                hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * (m + 1))) =
              hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * (m + 1))) := by
          simp
        have hrest :
            ∑ s ∈ Finset.range (m + 1),
                (Nat.choose (b - s) (m + 1 - s) : ℂ) * (-1 : ℂ) ^ (m + 1 - s) *
                  hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) =
              -2 * (Nat.choose b (m + 1) : ℂ) := by
          have hcongr :
              ∑ s ∈ Finset.range (m + 1),
                  (Nat.choose (b - s) (m + 1 - s) : ℂ) * (-1 : ℂ) ^ (m + 1 - s) *
                    hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * s)) =
                ∑ s ∈ Finset.range (m + 1),
                  2 * (Nat.choose b (m + 1) : ℂ) *
                    ((-1 : ℂ) ^ (m + 1 - s) * (Nat.choose (m + 1) s : ℂ)) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mem_range] at hs
            rw [hprev s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
            have hchoose :
                Nat.choose (b - s) (m + 1 - s) * Nat.choose b s =
                  Nat.choose b (m + 1) * Nat.choose (m + 1) s := by
              have hcm := Nat.choose_mul (n := b) (k := m + 1) (s := s) (by omega)
              linarith
            have hchooseC :
                (Nat.choose (b - s) (m + 1 - s) : ℂ) * (Nat.choose b s : ℂ) =
                  (Nat.choose b (m + 1) : ℂ) * (Nat.choose (m + 1) s : ℂ) := by
              exact_mod_cast hchoose
            calc (Nat.choose (b - s) (m + 1 - s) : ℂ) * (-1 : ℂ) ^ (m + 1 - s) *
                  (2 * (Nat.choose b s : ℂ))
                = 2 * ((Nat.choose (b - s) (m + 1 - s) : ℂ) * (Nat.choose b s : ℂ)) *
                    (-1 : ℂ) ^ (m + 1 - s) := by ring
              _ = 2 * ((Nat.choose b (m + 1) : ℂ) * (Nat.choose (m + 1) s : ℂ)) *
                    (-1 : ℂ) ^ (m + 1 - s) := by rw [hchooseC]
              _ = 2 * (Nat.choose b (m + 1) : ℂ) *
                    ((-1 : ℂ) ^ (m + 1 - s) * (Nat.choose (m + 1) s : ℂ)) := by ring
          rw [hcongr, ← Finset.mul_sum, hbin]
          ring
        rw [hdiag, hrest]
        constructor <;> intro h <;> linear_combination h
      constructor
      · intro h k hk
        rw [hsucc0] at hk
        have hprefix : ∀ j ∈ Finset.Icc 0 m,
            hsInner (tildeP α β φ n) (tildeP α β φ (n - 2 * j)) = 2 * (Nat.choose b j : ℂ) :=
          ih'.mp fun j hj ↦ h j (by rw [hsucc]; exact Or.inl hj)
        rcases hk with hk | rfl
        · exact hprefix k hk
        · exact (hstep hprefix).mp (h (m + 1) (by rw [hsucc]; exact Or.inr rfl))
      · intro h k hk
        rw [hsucc] at hk
        have hprefix : ∀ j ∈ Finset.Icc 1 m, overlapCoeff α β φ j = 0 :=
          ih'.mpr fun j hj ↦ h j (by rw [hsucc0]; exact Or.inl hj)
        rcases hk with hk | rfl
        · exact hprefix k hk
        · exact (hstep fun j hj ↦ h j (by rw [hsucc0]; exact Or.inl hj)).mpr
            (h (m + 1) (by rw [hsucc0]; exact Or.inr rfl))
  exact hind k_max hk2

end

end

end Papers.arxiv_2604_25807
