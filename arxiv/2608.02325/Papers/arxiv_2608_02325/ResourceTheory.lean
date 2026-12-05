module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02325.CliffordOps

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case DSE–OSE Comparison (`arXiv:2608.02325`, Theorem 1)

This module completes Theorem 1 (`lem:ose_upper_bound`, `main.tex:261-264`), combining the DSE
resource-monotone properties from `Defs.lean` with worst-case OSE lower bounds when $d \le N$:

* `exists_ose_eq_d_of_pauli`: for every non-identity Pauli string $P_0 \ne I^{\otimes N}$ and
  $d \le N$, there exist $U \in \mathsf{Arc}(N, d)$ and $\bx \in [-\pi, \pi]^d$ with
  $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)] = d$.
* `exists_ose_ge_linear_of_traceless`: for every nonzero traceless Hermitian observable $O$ and
  $d \le N$, spectral diagonalization + $GL_N(\mathbb{F}_2)$ permutation averaging yields
  $U \in \mathsf{Arc}(N, d)$ and $\bx \in [-\pi, \pi]^d$ with
  $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)] \ge \frac{\log_2(4/3)}{2} \cdot d$.
* `theorem_ose_upper_bound_pauli`, `theorem_ose_upper_bound`: full combined Theorem 1 statements.
* `ose_identity_eq_zero`: sharpness showing $O = I^{\otimes N}$ always has zero OSE.
* `witness_theorem_ose_upper_bound`: unconditional non-degenerate witness on $N = d = 2$.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory
open scoped BigOperators

/-- Single-qubit factors of the operator obtained by conjugating `pauliZString v` by
$H^{\otimes d}$ and $\mathrm{RZ}(\pi/4)^{\otimes d}$. -/
noncomputable def spreadFactor {N : ℕ} (d : ℕ) (v : Fin N → Bool) (j : Fin N) :
    Matrix Bool Bool ℂ :=
  if j.1 < d then
    (if v j then rotatedX else 1)
  else
    (if v j then Cslib.Quantum.pauliZ else 1)

theorem spread_pauliZString {N d : ℕ} (v : Fin N → Bool) :
    (rzPrefixUnitary N d (Real.pi / 4) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
      ((hadamardPrefix N d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        pauliStringMatrix N (pauliZString v) *
        (hadamardPrefix N d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)) *
      (rzPrefixUnitary N d (Real.pi / 4) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
    Matrix.of fun (y x : Fin N → Bool) => ∏ j : Fin N, spreadFactor d v j (y j) (x j) := by
  have hH1 : (hadamard1 : Matrix Bool Bool ℂ)ᴴ * (hadamard1 : Matrix Bool Bool ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hadamard1.2
  have hR1 : (rz1 (Real.pi / 4) : Matrix Bool Bool ℂ)ᴴ *
      (rz1 (Real.pi / 4) : Matrix Bool Bool ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (rz1 (Real.pi / 4)).2
  have h1 :
      (hadamardPrefix N d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        pauliStringMatrix N (pauliZString v) *
        (hadamardPrefix N d : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      Matrix.of fun (y x : Fin N → Bool) => ∏ j : Fin N,
        (if j.1 < d then (if v j then Cslib.Quantum.pauliX else 1)
         else (if v j then Cslib.Quantum.pauliZ else 1)) (y j) (x j) := by
    rw [hadamardPrefix_eq, pauliStringMatrix_eq_of, tensorUnitary_conj_prod]
    congr 1; funext y x
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjd : j.1 < d <;> cases hv : v j
    · simp [hjd, hv, hH1]
    · simp [hjd, hv, hadamard1_conj_Z]
    · simp [hjd, hv]
    · simp [hjd, hv]
  rw [h1, rzPrefixUnitary_eq, tensorUnitary_conj_prod]
  congr 1; funext y x
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjd : j.1 < d <;> cases hv : v j
  · simp [hjd, hv, spreadFactor, hR1]
  · simp [hjd, hv, spreadFactor, rz1_pi_div_four_conj_X]
  · simp [hjd, hv, spreadFactor]
  · simp [hjd, hv, spreadFactor]

/-- Reconstruct the pure-$Z$ bit vector `v` from any Pauli string `P` in the support of
`spreadFactor d v`. -/
def reconstructZVec {N : ℕ} (d : ℕ) (P : PauliString N) : Fin N → Bool :=
  fun j => if j.1 < d then decide (P j = .X ∨ P j = .Y) else decide (P j = .Z)

/-- Support predicate: `P` is a valid image of `reconstructZVec d P` under $H^{\otimes d}$ and
$\mathrm{RZ}(\pi/4)^{\otimes d}$. -/
abbrev isSpreadTarget {N : ℕ} (d : ℕ) (P : PauliString N) : Prop :=
  ∀ j : Fin N, if j.1 < d then P j ≠ .Z else (P j = .I ∨ P j = .Z)

/-- Prefix Hamming weight $w_d(v) = |\{j < d : v_j = \mathrm{true}\}|$. -/
def prefixWeight {N : ℕ} (d : ℕ) (v : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin N => j.1 < d ∧ v j = true).card

theorem norm_sq_pauliCoeff_spread {N : ℕ} (d : ℕ) (v : Fin N → Bool) (P : PauliString N) :
    ‖pauliCoeff (Matrix.of fun (y x : Fin N → Bool) =>
        ∏ j : Fin N, spreadFactor d v j (y j) (x j)) P‖ ^ 2 =
      if isSpreadTarget d P ∧ reconstructZVec d P = v then
        (2 : ℝ)⁻¹ ^ prefixWeight d v
      else 0 := by
  rw [pauliCoeff_tensorProd, norm_prod, ← Finset.prod_pow]
  have hfac : ∀ j : Fin N,
      ‖(2 : ℂ)⁻¹ * (pauli1Matrix (P j) * spreadFactor d v j).trace‖ ^ 2 =
        if (if j.1 < d then P j ≠ .Z else (P j = .I ∨ P j = .Z)) ∧
            reconstructZVec d P j = v j then
          (if j.1 < d ∧ v j = true then (2 : ℝ)⁻¹ else 1)
        else 0 := fun j => by
    by_cases hjd : j.1 < d
    · cases hv : v j
      · simp only [spreadFactor, hjd, hv, ↓reduceIte, Bool.false_eq_true, Matrix.mul_one,
          trace_pauli1Matrix, reconstructZVec]
        cases P j <;> simp
      · simp only [spreadFactor, hjd, hv, ↓reduceIte, trace_pauli1_mul_rotatedX, reconstructZVec]
        cases P j <;> simp
    · cases hv : v j
      · simp only [spreadFactor, hjd, hv, ↓reduceIte, Bool.false_eq_true, Matrix.mul_one,
          trace_pauli1Matrix, reconstructZVec]
        cases P j <;> simp
      · have htr : (pauli1Matrix (P j) * Cslib.Quantum.pauliZ).trace =
            if P j = .Z then 2 else 0 := by
          simpa [pauli1Matrix_Z] using trace_pauli1Matrix_mul (P j) .Z
        simp only [spreadFactor, hjd, hv, ↓reduceIte, htr, reconstructZVec]
        cases P j <;> simp
  simp_rw [hfac]
  by_cases hok : isSpreadTarget d P ∧ reconstructZVec d P = v
  · rcases hok with ⟨htgt, hrec⟩
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨htgt, hrec⟩ h]
    have heach : ∀ j : Fin N,
        (if (if j.1 < d then P j ≠ .Z else (P j = .I ∨ P j = .Z)) ∧
            reconstructZVec d P j = v j then
          (if j.1 < d ∧ v j = true then (2 : ℝ)⁻¹ else 1)
        else 0) = if j.1 < d ∧ v j = true then (2 : ℝ)⁻¹ else 1 := fun j => by
      have h1 := htgt j
      have h2 := congrFun hrec j
      simp [h1, h2]
    simp_rw [heach]
    rw [prefixWeight, ← Finset.prod_const, Finset.prod_filter]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hok]
    have hex : ∃ j : Fin N, ¬((if j.1 < d then P j ≠ .Z else (P j = .I ∨ P j = .Z)) ∧
        reconstructZVec d P j = v j) := by
      by_contra hall; push Not at hall
      exact hok ⟨fun j => (hall j).1, funext fun j => (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem pauliCoeff_spread_eq_zero_of_ne {N : ℕ} (d : ℕ) (v : Fin N → Bool) (P : PauliString N)
    (hne : reconstructZVec d P ≠ v) :
    pauliCoeff (Matrix.of fun (y x : Fin N → Bool) =>
      ∏ j : Fin N, spreadFactor d v j (y j) (x j)) P = 0 := by
  have hsq := norm_sq_pauliCoeff_spread d v P
  rw [ite_eq_right_iff.mpr fun h => absurd h.2 hne] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem card_spreadFiber {N : ℕ} (d : ℕ) (v : Fin N → Bool) :
    (Finset.univ.filter fun P : PauliString N =>
      isSpreadTarget d P ∧ reconstructZVec d P = v).card = 2 ^ prefixWeight d v := by
  let allowed : Fin N → Finset Pauli1 := fun j =>
    if j.1 < d then
      (if v j then {.X, .Y} else {.I})
    else
      (if v j then {.Z} else {.I})
  have hmem : ∀ P : PauliString N,
      (P ∈ Finset.univ.filter fun Q : PauliString N =>
        isSpreadTarget d Q ∧ reconstructZVec d Q = v) ↔ ∀ j : Fin N, P j ∈ allowed j := fun P => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSpreadTarget,
      reconstructZVec, funext_iff, allowed]
    constructor
    · rintro ⟨h1, h2⟩ j
      have hj1 := h1 j; have hj2 := h2 j
      by_cases hjd : j.1 < d
      · simp only [hjd, ↓reduceIte] at hj1 hj2 ⊢
        cases hv : v j <;> rw [hv] at hj2
        · generalize hP : P j = p; rw [hP] at hj1 hj2; cases p <;> simp at hj1 hj2 ⊢
        · generalize hP : P j = p; rw [hP] at hj1 hj2; cases p <;> simp at hj1 hj2 ⊢
      · simp only [hjd, ↓reduceIte] at hj1 hj2 ⊢
        cases hv : v j <;> rw [hv] at hj2
        · generalize hP : P j = p; rw [hP] at hj1 hj2; cases p <;> simp at hj1 hj2 ⊢
        · generalize hP : P j = p; rw [hP] at hj1 hj2; cases p <;> simp at hj1 hj2 ⊢
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have hj := h j
        by_cases hjd : j.1 < d
        · simp only [hjd, ↓reduceIte] at hj ⊢
          cases hv : v j
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hj
            simp [hj]
          · simp only [hv, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hP | hP <;> simp [hP]
        · simp only [hjd, ↓reduceIte] at hj ⊢
          cases hv : v j <;> simp [hv] at hj <;> simp [hj]
      · have hj := h j
        by_cases hjd : j.1 < d
        · simp only [hjd, ↓reduceIte] at hj ⊢
          cases hv : v j
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hj
            simp [hj]
          · simp only [hv, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with hP | hP <;> simp [hP]
        · simp only [hjd, ↓reduceIte] at hj ⊢
          cases hv : v j <;> simp [hv] at hj <;> simp [hj]
  have heq : (Finset.univ.filter fun P : PauliString N =>
      isSpreadTarget d P ∧ reconstructZVec d P = v) = Fintype.piFinset allowed := by
    ext P; rw [hmem, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ j : Fin N, (allowed j).card = if j.1 < d ∧ v j = true then 2 else 1 := fun j => by
    by_cases hjd : j.1 < d <;> cases hv : v j <;> simp [allowed, hjd, hv]
  simp_rw [hcard]
  rw [prefixWeight, ← Finset.prod_const, Finset.prod_filter]

/-- Exact worst-case OSE lower bound for any non-identity Pauli observable:
for $d \le N$ and $P_0 \ne I^{\otimes N}$, there exist $U \in \mathsf{Arc}(N, d)$ and
$\bx \in [-\pi, \pi]^d$ with $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)] = d$. -/
theorem exists_ose_eq_d_of_pauli {N d : ℕ} (hd : d ≤ N) {α : ℝ} (hα : 0 < α)
    {P₀ : PauliString N} (hP₀ : P₀ ≠ pauliId N) :
    ∃ (U : ParamCircuit N d) (x : Fin d → ℝ),
      (∀ j, x j ∈ Set.Icc (-Real.pi) Real.pi) ∧
      ose α (heisenbergObs U (pauliStringMatrix N P₀) x) = (d : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{ wires := Fin.elim0, blocks := fun _ => 1 }, Fin.elim0,
      fun j => Fin.elim0 j, ?_⟩
    rw [heisenbergObs_eq, ParamCircuit.eval_zero]
    simp [ose_pauliStringMatrix hα]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let u0 : Fin N → Bool := fun j => decide (P₀ j ≠ .I)
    let v0 : Fin N → Bool := fun j => decide (j.1 < d)
    have hu0_ne : boolVecEquivZMod2 N u0 ≠ 0 := by
      intro h0
      apply hP₀; funext j
      have hj := congrFun h0 j
      simp only [boolVecEquivZMod2_apply, u0, Pi.zero_apply] at hj
      by_cases hPj : P₀ j = .I
      · rw [pauliId_apply]; exact hPj
      · simp [hPj] at hj
    have hv0_ne : boolVecEquivZMod2 N v0 ≠ 0 := by
      intro h0
      have hj := congrFun h0 ⟨0, lt_of_lt_of_le hdpos hd⟩
      simp [v0, hdpos] at hj
    obtain ⟨A, hA⟩ := exists_linearEquiv_zmod2_apply hu0_ne hv0_ne
    let V1 := tensorUnitary (fun j => cliffordToZ1 (P₀ j))
    let V2 := permUnitary (linearEquivAdjPerm A)
    let V3 := hadamardPrefix N d
    let V_out := V1 * V2 * V3
    let U := prefixRotCircuit hd V_out
    refine ⟨U, fun _ => Real.pi / 4,
      fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hstep1 : (V1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        pauliStringMatrix N P₀ * (V1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        pauliStringMatrix N (pauliZString u0) := by
      rw [pauliStringMatrix_eq_of, tensorUnitary_conj_prod]
      ext y x
      simp only [Matrix.of_apply, pauliStringMatrix_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [cliffordToZ1_conj]
      by_cases hPj : P₀ j = .I <;> simp [hPj, u0]
    have hstep2 : (V2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ *
        pauliStringMatrix N (pauliZString u0) *
        (V2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        pauliStringMatrix N (pauliZString v0) := by
      rw [permUnitary_linearEquivAdjPerm_conj_pauliZ, hA, Equiv.symm_apply_apply]
    have hobs : heisenbergObs U (pauliStringMatrix N P₀) (fun _ => Real.pi / 4) =
        Matrix.of fun (y x : Fin N → Bool) => ∏ j : Fin N, spreadFactor d v0 j (y j) (x j) := by
      rw [heisenbergObs_eq, eval_prefixRotCircuit]
      let R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := rzPrefixUnitary N d (Real.pi / 4)
      let M3 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := V3
      let M2 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := V2
      let M1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := V1
      have hreassoc :
          (V_out * rzPrefixUnitary N d (Real.pi / 4) : Matrix _ _ ℂ)ᴴ *
            pauliStringMatrix N P₀ *
            (V_out * rzPrefixUnitary N d (Real.pi / 4) : Matrix _ _ ℂ) =
          Rᴴ * (M3ᴴ * (M2ᴴ * (M1ᴴ * pauliStringMatrix N P₀ * M1) * M2) * M3) * R := by
        simp only [V_out, R, M3, M2, M1, Submonoid.coe_mul, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
      rw [hreassoc, hstep1, hstep2]
      exact spread_pauliZString v0
    rw [hobs, ose_eq_renyiEntropy]
    simp_rw [norm_sq_pauliCoeff_spread]
    let S := Finset.univ.filter fun P : PauliString N =>
      isSpreadTarget d P ∧ reconstructZVec d P = v0
    have hw_v0 : prefixWeight d v0 = d := by
      rw [prefixWeight]
      have hfilt : (Finset.univ.filter fun j : Fin N => j.1 < d ∧ v0 j = true) =
          Finset.univ.filter fun j : Fin N => j.1 < d := by
        ext j; simp [v0]
      rw [hfilt]
      let emb : Fin d ↪ Fin N := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hd⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hmap : Finset.univ.filter (fun j : Fin N => j.1 < d) = Finset.univ.map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
      rw [hmap, Finset.card_map, Finset.card_fin]
    have hcardS : S.card = 2 ^ d := by simpa [S, hw_v0] using card_spreadFiber d v0
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hcardS]; positivity)
    have hwt_eq : (fun P : PauliString N =>
        if isSpreadTarget d P ∧ reconstructZVec d P = v0 then (2 : ℝ)⁻¹ ^ prefixWeight d v0
        else 0) = fun P => if P ∈ S then (2 : ℝ)⁻¹ ^ d else 0 := by
      funext P; simp [S, hw_v0]
    rw [hwt_eq, renyiEntropy_uniform_on hα S hSne (by positivity), hcardS, Nat.cast_pow,
      Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Every diagonal matrix has zero Pauli coefficient on any Pauli string containing $X$ or $Y$. -/
private theorem pauliCoeff_diagonal_eq_zero_of_not_pureZ {N : ℕ}
    (diag : (Fin N → Bool) → ℂ) (P : PauliString N)
    (hP : ∃ j : Fin N, P j = .X ∨ P j = .Y) :
    pauliCoeff (Matrix.diagonal diag) P = 0 := by
  rw [pauliCoeff_eq, Matrix.trace]
  have hzero : ∀ x : Fin N → Bool, (pauliStringMatrix N P * Matrix.diagonal diag) x x = 0 := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [Matrix.diagonal_apply_eq, pauliStringMatrix_apply]
      obtain ⟨j, hj⟩ := hP
      have hprod0 : ∏ k : Fin N, pauli1Matrix (P k) (x k) (x k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rcases hj with hX | hY
        · rw [hX]; cases x j <;> simp
        · rw [hY]; cases x j <;> simp
      rw [hprod0, zero_mul]
    · intro k _ hkx; simp [Matrix.diagonal_apply_ne _ hkx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp [Matrix.diag_apply, hzero]

/-- Any diagonal matrix expands exclusively in pure-$Z$ Pauli strings. -/
private theorem diagonal_eq_sum_pauliZ {N : ℕ} (diag : (Fin N → Bool) → ℂ) :
    Matrix.diagonal diag =
      ∑ u : Fin N → Bool,
        pauliCoeff (Matrix.diagonal diag) (pauliZString u) •
          pauliStringMatrix N (pauliZString u) := by
  conv_lhs => rw [pauliExpansion (Matrix.diagonal diag)]
  let emb : (Fin N → Bool) ↪ PauliString N :=
    ⟨pauliZString, fun u v h => by
      funext j; have hj := congrFun h j
      cases hu : u j <;> cases hv : v j <;> simp [hu, hv] at hj ⊢⟩
  have hsum_emb :
      ∑ u : Fin N → Bool,
        pauliCoeff (Matrix.diagonal diag) (pauliZString u) •
          pauliStringMatrix N (pauliZString u) =
      ∑ P ∈ Finset.univ.map emb,
        pauliCoeff (Matrix.diagonal diag) P • pauliStringMatrix N P := by
    rw [Finset.sum_map]; rfl
  rw [hsum_emb]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun P _ hPnot => ?_
  have hex : ∃ j : Fin N, P j = .X ∨ P j = .Y := by
    by_contra hall; push Not at hall
    apply hPnot; rw [Finset.mem_map]
    refine ⟨fun j => decide (P j = .Z), Finset.mem_univ _, ?_⟩
    funext j
    have ⟨hX, hY⟩ := hall j
    change pauliZString (fun j => decide (P j = .Z)) j = P j
    rw [pauliZString_apply]
    cases hPj : P j <;> simp_all
  rw [pauliCoeff_diagonal_eq_zero_of_not_pureZ diag P hex, zero_smul]

/-- Exact average of $2^{-w_d(v)}$ over all $v \in \{0, 1\}^N$: equals $(3/4)^d$ when $d \le N$. -/
private theorem sum_inv_two_pow_prefixWeight {N d : ℕ} (hd : d ≤ N) :
    ∑ v : Fin N → Bool, (2 : ℝ)⁻¹ ^ prefixWeight d v = (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ d := by
  have hterm : ∀ v : Fin N → Bool,
      (2 : ℝ)⁻¹ ^ prefixWeight d v =
        ∏ j : Fin N, (if j.1 < d ∧ v j = true then (2 : ℝ)⁻¹ else 1) := fun v => by
    rw [prefixWeight, ← Finset.prod_const, Finset.prod_filter]
  simp_rw [hterm]
  rw [(Fintype.prod_sum
    (fun (j : Fin N) (b : Bool) => if j.1 < d ∧ b = true then (2 : ℝ)⁻¹ else 1)).symm]
  have hfac : ∀ j : Fin N,
      (∑ b : Bool, if j.1 < d ∧ b = true then (2 : ℝ)⁻¹ else 1) =
        2 * (if j.1 < d then (3 / 4 : ℝ) else 1) := fun j => by
    rw [Fintype.sum_bool]
    by_cases hjd : j.1 < d <;> simp [hjd] <;> norm_num
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  rw [← Finset.prod_filter]
  let emb : Fin d ↪ Fin N := ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hd⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : Finset.univ.filter (fun j : Fin N => j.1 < d) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [hmap, Finset.prod_map, Finset.prod_const, Finset.card_fin]

/-- General worst-case OSE lower bound for any nonzero traceless Hermitian observable:
for $d \le N$ and any Hermitian $O \ne 0$ with $\mathrm{Tr}(O) = 0$, there exist
$U \in \mathsf{Arc}(N, d)$ and $\bx \in [-\pi, \pi]^d$ such that
$\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)] \ge \frac{\log_2(4/3)}{2} \cdot d$
for all $\alpha > 0$. -/
theorem exists_ose_ge_linear_of_traceless {N d : ℕ} (hd : d ≤ N) {α : ℝ} (hα : 0 < α)
    {O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hOherm : O.IsHermitian)
    (hOtr : O.trace = 0) (hOne : O ≠ 0) :
    ∃ (U : ParamCircuit N d) (x : Fin d → ℝ),
      (∀ j, x j ∈ Set.Icc (-Real.pi) Real.pi) ∧
      (Real.logb 2 (4 / 3) / 2) * (d : ℝ) ≤ ose α (heisenbergObs U O x) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{ wires := Fin.elim0, blocks := fun _ => 1 }, Fin.elim0,
      fun j => Fin.elim0 j, ?_⟩
    simpa using
      ose_nonneg hα (heisenbergObs { wires := Fin.elim0, blocks := fun _ => 1 } O Fin.elim0)
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let Wspec : Matrix.unitaryGroup (Fin N → Bool) ℂ := hOherm.eigenvectorUnitary
    let diag : (Fin N → Bool) → ℂ := fun i => (hOherm.eigenvalues i : ℂ)
    have hdiag_eq :
        (Wspec : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * O *
          (Wspec : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = Matrix.diagonal diag := by
      have h := hOherm.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Wspec, diag, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
        using h
    let c : (Fin N → Bool) → ℂ := fun u => pauliCoeff (Matrix.diagonal diag) (pauliZString u)
    have hc0 : c (fun _ => false) = 0 := by
      have htr_diag : (Matrix.diagonal diag).trace = 0 := by
        rw [← hdiag_eq, Matrix.trace_mul_cycle]
        have hWW : (Wspec : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
            (Wspec : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Wspec.2
        rw [hWW, Matrix.one_mul, hOtr]
      have hid : pauliZString (fun _ : Fin N => false) = pauliId N := by
        funext j; rw [pauliZString_apply, pauliId_apply]; simp
      rw [show c (fun _ => false) = pauliCoeff (Matrix.diagonal diag) (pauliId N) by
        dsimp only [c]; rw [hid]]
      rw [pauliCoeff_eq, pauliStringMatrix_pauliId, Matrix.one_mul, htr_diag, mul_zero]
    let Z : ℝ := ∑ u : Fin N → Bool, ‖c u‖ ^ 2
    have hZ_eq_parseval : Z = ∑ P : PauliString N, ‖pauliCoeff O P‖ ^ 2 := by
      rw [← pauli_parseval_unitary_conj Wspec O, hdiag_eq]
      let emb : (Fin N → Bool) ↪ PauliString N :=
        ⟨pauliZString, fun u v h => by
          funext j; have hj := congrFun h j
          cases hu : u j <;> cases hv : v j <;> simp [hu, hv] at hj ⊢⟩
      have hsum_emb : Z = ∑ P ∈ Finset.univ.map emb, ‖pauliCoeff (Matrix.diagonal diag) P‖ ^ 2 := by
        rw [Finset.sum_map]; rfl
      rw [hsum_emb]
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hPnot => ?_
      have hex : ∃ j : Fin N, P j = .X ∨ P j = .Y := by
        by_contra hall; push Not at hall
        apply hPnot; rw [Finset.mem_map]
        refine ⟨fun j => decide (P j = .Z), Finset.mem_univ _, ?_⟩
        funext j
        have ⟨hX, hY⟩ := hall j
        change pauliZString (fun j => decide (P j = .Z)) j = P j
        rw [pauliZString_apply]
        cases hPj : P j <;> simp_all
      rw [pauliCoeff_diagonal_eq_zero_of_not_pureZ diag P hex, norm_zero, sq, mul_zero]
    have hZ_pos : 0 < Z := by
      rw [hZ_eq_parseval]; exact pauli_parseval_pos_of_ne_zero hOne
    -- Finite type of GL_N(F_2)
    let G := (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)
    have hFinG : Finite G :=
      Finite.of_injective (fun A : G => (A : (Fin N → ZMod 2) → (Fin N → ZMod 2)))
        (fun _ _ h => LinearEquiv.ext fun x => congrFun h x)
    let : Fintype G := Fintype.ofFinite G
    have hG_nonempty : (Finset.univ : Finset G).Nonempty :=
      ⟨LinearEquiv.refl _ _, Finset.mem_univ _⟩
    -- Average of `2^(-w_d(A u))` over A ∈ GL_N(F_2) for any nonzero u
    have havg_u : ∀ u : Fin N → Bool, u ≠ (fun _ => false) →
        ∑ A : G, (2 : ℝ)⁻¹ ^ prefixWeight d
            ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u))) ≤
          (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d := by
      intro u hu
      have huZ : boolVecEquivZMod2 N u ≠ 0 := by
        intro h0; apply hu; funext j
        have hj := congrFun h0 j
        cases huj : u j
        · rfl
        · simp [huj] at hj
      let nz : Finset (Fin N → ZMod 2) := Finset.univ.filter fun v => v ≠ 0
      have hnz_card : nz.card = 2 ^ N - 1 := by
        have h : nz = Finset.univ.erase (0 : Fin N → ZMod 2) := by ext v; simp [nz]
        rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
      let fiberG (v : Fin N → ZMod 2) : Finset G :=
        Finset.univ.filter fun A : G => A (boolVecEquivZMod2 N u) = v
      have hfiber_eq : ∀ v ∈ nz, (fiberG v).card = (fiberG (boolVecEquivZMod2 N u)).card := by
        intro v hv
        have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
        obtain ⟨B, hB⟩ := exists_linearEquiv_zmod2_apply huZ hv0
        refine Finset.card_bij (fun A _ => A.trans B.symm) ?_ ?_ ?_
        · intro A hA
          simp only [fiberG, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
          rw [LinearEquiv.trans_apply, hA, ← hB, LinearEquiv.symm_apply_apply]
        · intro A₁ _ A₂ _ h
          apply LinearEquiv.ext; intro x
          exact B.symm.injective
            (by simpa [LinearEquiv.trans_apply] using LinearEquiv.congr_fun h x)
        · intro A hA
          refine ⟨A.trans B, ?_, ?_⟩
          · simp only [fiberG, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            rw [LinearEquiv.trans_apply, hA, hB]
          · apply LinearEquiv.ext; intro x; simp
      have hdisj : (Finset.univ : Finset G) = nz.biUnion fiberG := by
        ext A
        simp only [Finset.mem_univ, Finset.mem_biUnion, nz, fiberG, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨A (boolVecEquivZMod2 N u), fun h => huZ (A.map_eq_zero_iff.mp h), rfl⟩
      have hpw_disj : Set.PairwiseDisjoint (nz : Set (Fin N → ZMod 2)) fiberG := by
        intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro A h1 h2
        simp only [fiberG, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      have hsum_card : (Fintype.card G : ℝ) =
          (nz.card : ℝ) * ((fiberG (boolVecEquivZMod2 N u)).card : ℝ) := by
        have hnat : Fintype.card G = ∑ v ∈ nz, (fiberG v).card := by
          rw [← Finset.card_univ, hdisj, Finset.card_biUnion hpw_disj]
        rw [hnat, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul]
        push_cast; ring
      have hgroup :
          ∑ A : G, (2 : ℝ)⁻¹ ^ prefixWeight d
              ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u))) =
          ((fiberG (boolVecEquivZMod2 N u)).card : ℝ) *
            ∑ v ∈ nz, (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm v) := by
        conv_lhs => rw [hdisj]
        rw [Finset.sum_biUnion hpw_disj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hconst : ∀ A ∈ fiberG v,
            (2 : ℝ)⁻¹ ^ prefixWeight d
              ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u))) =
            (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm v) := fun A hA => by
          rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_eq v hv]
      have hsum_nz : ∑ v ∈ nz, (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm v) =
          (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ d - 1 := by
        have hall : ∑ v : Fin N → ZMod 2,
            (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm v) =
            (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ d := by
          rw [← sum_inv_two_pow_prefixWeight hd]
          exact (Fintype.sum_equiv (boolVecEquivZMod2 N) _ _ fun w => by simp).symm
        have h0_val : (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm 0) = 1 := by
          have hpw : prefixWeight d ((boolVecEquivZMod2 N).symm 0) = 0 := by
            simp [prefixWeight]
          rw [hpw, pow_zero]
        have hsplit : nz = Finset.univ.erase (0 : Fin N → ZMod 2) := by ext v; simp [nz]
        rw [hsplit]
        linarith [Finset.add_sum_erase Finset.univ
          (fun v : Fin N → ZMod 2 => (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm v))
          (Finset.mem_univ 0)]
      have hnz_le : (2 : ℝ) ^ N * (3 / 4 : ℝ) ^ d - 1 ≤ (nz.card : ℝ) * (3 / 4 : ℝ) ^ d := by
        have h2ge1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
        have hcast : (nz.card : ℝ) = (2 : ℝ) ^ N - 1 := by
          rw [hnz_card, Nat.cast_sub h2ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [hcast]
        have hpow_le : (3 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      rw [hgroup, hsum_nz, hsum_card]
      calc
        ((fiberG (boolVecEquivZMod2 N u)).card : ℝ) * ((2 : ℝ) ^ N * (3 / 4 : ℝ) ^ d - 1)
          ≤ ((fiberG (boolVecEquivZMod2 N u)).card : ℝ) * ((nz.card : ℝ) * (3 / 4 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hnz_le (Nat.cast_nonneg _)
        _ = (nz.card : ℝ) * ((fiberG (boolVecEquivZMod2 N u)).card : ℝ) * (3 / 4 : ℝ) ^ d := by
            ring
    let score (A : G) : ℝ :=
      ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) *
        (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u)))
    have hsum_score : ∑ A : G, score A ≤ (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d := by
      dsimp only [score]
      rw [Finset.sum_comm]
      calc
        ∑ u : Fin N → Bool, ∑ A : G, (‖c u‖ ^ 2 / Z) *
            (2 : ℝ)⁻¹ ^ prefixWeight d ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u)))
          = ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) *
              ∑ A : G, (2 : ℝ)⁻¹ ^ prefixWeight d
                ((boolVecEquivZMod2 N).symm (A (boolVecEquivZMod2 N u))) := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) * ((Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d) := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hu : u = fun _ => false
            · subst hu; simp [hc0]
            · exact mul_le_mul_of_nonneg_left (havg_u u hu) (div_nonneg (sq_nonneg _) hZ_pos.le)
        _ = (∑ u : Fin N → Bool, ‖c u‖ ^ 2 / Z) * ((Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d) :=
            (Finset.sum_mul _ _ _).symm
        _ = (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d := by
            rw [← Finset.sum_div, show ∑ u : Fin N → Bool, ‖c u‖ ^ 2 = Z from rfl,
              div_self hZ_pos.ne', one_mul]
    have hexA : ∃ A : G, score A ≤ (3 / 4 : ℝ) ^ d := by
      by_contra hall
      push Not at hall
      have hgt : (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d < ∑ A : G, score A := by
        have hconst : (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ d =
            ∑ _A : G, (3 / 4 : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hconst]
        exact Finset.sum_lt_sum_of_nonempty hG_nonempty fun A _ => hall A
      linarith
    obtain ⟨A, hAscore⟩ := hexA
    let V_out := Wspec * permUnitary (linearEquivAdjPerm A) * hadamardPrefix N d
    let U := prefixRotCircuit hd V_out
    refine ⟨U, fun _ => Real.pi / 4,
      fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    let bijBool : Equiv.Perm (Fin N → Bool) :=
      (boolVecEquivZMod2 N).trans (A.toEquiv.trans (boolVecEquivZMod2 N).symm)
    have hobs : heisenbergObs U O (fun _ => Real.pi / 4) =
        ∑ u : Fin N → Bool, c u •
          Matrix.of (fun (y x : Fin N → Bool) =>
            ∏ j : Fin N, spreadFactor d (bijBool u) j (y j) (x j)) := by
      rw [heisenbergObs_eq, eval_prefixRotCircuit]
      let R : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := rzPrefixUnitary N d (Real.pi / 4)
      let H : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := hadamardPrefix N d
      let Pperm : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := permUnitary (linearEquivAdjPerm A)
      let W : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := Wspec
      have hstep :
          (V_out * rzPrefixUnitary N d (Real.pi / 4) : Matrix _ _ ℂ)ᴴ * O *
            (V_out * rzPrefixUnitary N d (Real.pi / 4) : Matrix _ _ ℂ) =
          Rᴴ * (Hᴴ * (Ppermᴴ * (Wᴴ * O * W) * Pperm) * H) * R := by
        simp only [V_out, R, H, Pperm, W, Submonoid.coe_mul, Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
      rw [hstep, hdiag_eq, diagonal_eq_sum_pauliZ]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      have hconjP : Ppermᴴ * pauliStringMatrix N (pauliZString u) * Pperm =
          pauliStringMatrix N (pauliZString (bijBool u)) :=
        permUnitary_linearEquivAdjPerm_conj_pauliZ A u
      have hinner :
          Rᴴ * (Hᴴ * (Ppermᴴ * pauliStringMatrix N (pauliZString u) * Pperm) * H) * R =
          Matrix.of fun (y x : Fin N → Bool) =>
            ∏ j : Fin N, spreadFactor d (bijBool u) j (y j) (x j) := by
        rw [hconjP]
        exact spread_pauliZString (bijBool u)
      simpa [Matrix.mul_assoc] using hinner
    let obs := heisenbergObs U O (fun _ => Real.pi / 4)
    have hZ_obs : ∑ P : PauliString N, ‖pauliCoeff obs P‖ ^ 2 = Z := by
      rw [hZ_eq_parseval]
      dsimp only [obs]
      rw [heisenbergObs_eq]
      exact pauli_parseval_unitary_conj (U.eval (fun _ => Real.pi / 4)) O
    have hcoeff_obs : ∀ P : PauliString N,
        ‖pauliCoeff obs P‖ ^ 2 =
          if isSpreadTarget d P then
            ‖c (bijBool.symm (reconstructZVec d P))‖ ^ 2 *
              (2 : ℝ)⁻¹ ^ prefixWeight d (reconstructZVec d P)
          else 0 := fun P => by
      have hlin : pauliCoeff obs P =
          ∑ u : Fin N → Bool, c u *
            pauliCoeff (Matrix.of fun (y x : Fin N → Bool) =>
              ∏ j : Fin N, spreadFactor d (bijBool u) j (y j) (x j)) P := by
        dsimp only [obs]
        rw [hobs, pauliCoeff_sum]
        refine Finset.sum_congr rfl fun u _ => pauliCoeff_smul _ _ _
      rw [hlin, Finset.sum_eq_single (bijBool.symm (reconstructZVec d P))]
      · rw [Equiv.apply_symm_apply, norm_mul, mul_pow, norm_sq_pauliCoeff_spread]
        simp [mul_ite]
      · intro u _ hne
        have hne' : reconstructZVec d P ≠ bijBool u := fun h =>
          hne (by rw [h, Equiv.symm_apply_apply])
        rw [pauliCoeff_spread_eq_zero_of_ne d (bijBool u) P hne', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_sq_le :
        ∑ P : PauliString N, (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) ≤ (3 / 4 : ℝ) ^ d := by
      have hsum_fiber :
          ∑ P : PauliString N, (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) =
          ∑ v : Fin N → Bool,
            (‖c (bijBool.symm v)‖ ^ 2 / Z) ^ 2 * (2 : ℝ)⁻¹ ^ prefixWeight d v := by
        let fib (v : Fin N → Bool) : Finset (PauliString N) :=
          Finset.univ.filter fun P => isSpreadTarget d P ∧ reconstructZVec d P = v
        have hpart :
            ∑ P : PauliString N, (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) =
            ∑ v : Fin N → Bool, ∑ P ∈ fib v, (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) := by
          rw [← Finset.sum_biUnion]
          · symm
            refine Finset.sum_subset (Finset.subset_univ _) fun P _ hPnot => ?_
            have hnt : ¬isSpreadTarget d P := by
              intro ht
              apply hPnot; rw [Finset.mem_biUnion]
              exact ⟨reconstructZVec d P, Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ P, ht, rfl⟩⟩
            rw [hcoeff_obs P, ite_eq_right_iff.mpr fun h => absurd h hnt, zero_div,
              Real.zero_rpow (by norm_num)]
          · intro v₁ _ v₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro P h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        rw [hpart]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hconst : ∀ P ∈ fib v,
            (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) =
              ((‖c (bijBool.symm v)‖ ^ 2 / Z) * (2 : ℝ)⁻¹ ^ prefixWeight d v) ^ 2 := fun P hP => by
          have ⟨ht, hrec⟩ := (Finset.mem_filter.mp hP).2
          rw [hcoeff_obs P, ite_eq_left_iff.mpr fun h => absurd ht h, hrec, Real.rpow_two,
            mul_div_right_comm]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcf : (fib v).card = 2 ^ prefixWeight d v := card_spreadFiber d v
        rw [hcf, Nat.cast_pow, Nat.cast_ofNat]
        have h2ne : (2 : ℝ) ^ prefixWeight d v ≠ 0 := by positivity
        rw [mul_pow, inv_pow]
        field_simp [h2ne]
      rw [hsum_fiber]
      have hreidx :
          ∑ v : Fin N → Bool,
            (‖c (bijBool.symm v)‖ ^ 2 / Z) ^ 2 * (2 : ℝ)⁻¹ ^ prefixWeight d v =
          ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) ^ 2 * (2 : ℝ)⁻¹ ^ prefixWeight d (bijBool u) :=
        (Fintype.sum_equiv bijBool _ _ fun u => by simp).symm
      rw [hreidx]
      calc
        ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) ^ 2 * (2 : ℝ)⁻¹ ^ prefixWeight d (bijBool u)
          ≤ ∑ u : Fin N → Bool, (‖c u‖ ^ 2 / Z) * (2 : ℝ)⁻¹ ^ prefixWeight d (bijBool u) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hq0 : 0 ≤ ‖c u‖ ^ 2 / Z := div_nonneg (sq_nonneg _) hZ_pos.le
            have hq1 : ‖c u‖ ^ 2 / Z ≤ 1 :=
              (div_le_one hZ_pos).mpr
                (Finset.single_le_sum (fun w _ => sq_nonneg (‖c w‖)) (Finset.mem_univ u))
            rw [sq]
            exact mul_le_of_le_one_right hq0 hq1
        _ = score A := rfl
        _ ≤ (3 / 4 : ℝ) ^ d := hAscore
    have hose2 : (d : ℝ) * Real.logb 2 (4 / 3) ≤ ose 2 obs := by
      rw [ose_eq_renyiEntropy, renyiEntropy_of_ne_one (by norm_num) (by rw [hZ_obs]; exact hZ_pos)]
      rw [hZ_obs]
      have h12 : ((1 : ℝ) - 2)⁻¹ = -1 := by norm_num
      rw [h12, neg_one_mul]
      have hsum_pos : 0 < ∑ P : PauliString N, (‖pauliCoeff obs P‖ ^ 2 / Z) ^ (2 : ℝ) := by
        have hex : ∃ P : PauliString N, 0 < ‖pauliCoeff obs P‖ ^ 2 := by
          by_contra hall; push Not at hall
          have hle : ∑ P : PauliString N, ‖pauliCoeff obs P‖ ^ 2 ≤ 0 :=
            Finset.sum_nonpos fun P _ => hall P
          linarith
        obtain ⟨P, hP⟩ := hex
        exact Finset.sum_pos' (fun Q _ => Real.rpow_nonneg (div_nonneg (sq_nonneg _) hZ_pos.le) 2)
          ⟨P, Finset.mem_univ P, Real.rpow_pos_of_pos (div_pos hP hZ_pos) 2⟩
      have hlog := Real.logb_le_logb_of_le one_lt_two hsum_pos hsum_sq_le
      rw [Real.logb_pow] at hlog
      have hneg : -((d : ℝ) * Real.logb 2 (3 / 4)) = (d : ℝ) * Real.logb 2 (4 / 3) := by
        have hinv : (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ := by norm_num
        rw [hinv, Real.logb_inv]; ring
      linarith
    have hhalf : ose 2 obs / 2 ≤ ose α obs := half_ose_two_le hα obs
    linarith

/-- **Theorem 1 (`lem:ose_upper_bound`, `main.tex:261-264`, Pauli observables)**:
For any $\alpha > 0$, any initial state $\rho_0$, any input distribution $\mu$, and any
non-identity Pauli observable $O = P_0 \ne I^{\otimes N}$:
1. DSE is non-negative (`0 ≤ dse α μ U ρ₀ O`),
2. DSE is invariant under fixed unitary gates (`dse α μ (U.precompose W) ρ₀ O = dse α μ U ρ₀ O`),
3. Worst-case DSE over $\mathsf{Arc}(N, d)$ satisfies $\sup_U \mathcal{M}^{(\alpha)} \le
   (\log_2 3) \cdot d$, and
4. Whenever $d \le N$, there exist $U \in \mathsf{Arc}(N, d)$ and $\bx \in [-\pi, \pi]^d$
   with $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)] = d$. -/
theorem theorem_ose_upper_bound_pauli {N d : ℕ} (hd : d ≤ N) {α : ℝ} (hα : 0 < α)
    (μ : Measure (Fin d → ℝ)) (ρ₀ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    {P₀ : PauliString N} (hP₀ : P₀ ≠ pauliId N) :
    (∀ U : ParamCircuit N d, 0 ≤ dse α μ U ρ₀ (pauliStringMatrix N P₀)) ∧
    (∀ (U : ParamCircuit N d) (W : Matrix.unitaryGroup (Fin N → Bool) ℂ),
      dse α μ (U.precompose W) ρ₀ (pauliStringMatrix N P₀) =
        dse α μ U ρ₀ (pauliStringMatrix N P₀)) ∧
    (sSup { r : ℝ | ∃ U : ParamCircuit N d, r = dse α μ U ρ₀ (pauliStringMatrix N P₀) } ≤
      (d : ℝ) * Real.logb 2 3) ∧
    (∃ (U : ParamCircuit N d) (x : Fin d → ℝ),
      (∀ j, x j ∈ Set.Icc (-Real.pi) Real.pi) ∧
      ose α (heisenbergObs U (pauliStringMatrix N P₀) x) = (d : ℝ)) :=
  ⟨fun U => dse_nonneg hα μ U ρ₀ _,
   fun U W => dse_precompose_fixed α μ U W ρ₀ _,
   sSup_dse_le_mul_logb_three hα μ ρ₀ _,
   exists_ose_eq_d_of_pauli hd hα hP₀⟩

/-- **Theorem 1 (`lem:ose_upper_bound`, `main.tex:261-264`, general traceless Hermitian
observables)**: same resource-monotone and worst-case DSE–OSE comparison for every nonzero
traceless Hermitian observable $O$. -/
theorem theorem_ose_upper_bound {N d : ℕ} (hd : d ≤ N) {α : ℝ} (hα : 0 < α)
    (μ : Measure (Fin d → ℝ)) (ρ₀ O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hOherm : O.IsHermitian) (hOtr : O.trace = 0) (hOne : O ≠ 0) :
    (∀ U : ParamCircuit N d, 0 ≤ dse α μ U ρ₀ O) ∧
    (∀ (U : ParamCircuit N d) (W : Matrix.unitaryGroup (Fin N → Bool) ℂ),
      dse α μ (U.precompose W) ρ₀ O = dse α μ U ρ₀ O) ∧
    (sSup { r : ℝ | ∃ U : ParamCircuit N d, r = dse α μ U ρ₀ O } ≤ (d : ℝ) * Real.logb 2 3) ∧
    (∃ (U : ParamCircuit N d) (x : Fin d → ℝ),
      (∀ j, x j ∈ Set.Icc (-Real.pi) Real.pi) ∧
      (Real.logb 2 (4 / 3) / 2) * (d : ℝ) ≤ ose α (heisenbergObs U O x)) :=
  ⟨fun U => dse_nonneg hα μ U ρ₀ O,
   fun U W => dse_precompose_fixed α μ U W ρ₀ O,
   sSup_dse_le_mul_logb_three hα μ ρ₀ O,
   exists_ose_ge_linear_of_traceless hd hα hOherm hOtr hOne⟩

/-- Sharpness note: the tracelessness / non-identity requirement for the OSE lower bound is
necessary, since $O = I^{\otimes N}$ satisfies $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[U^\dagger
I U] = 0$ for every circuit $U$ and every $d$. -/
theorem ose_identity_eq_zero {N d : ℕ} {α : ℝ} (hα : 0 < α) (U : ParamCircuit N d)
    (x : Fin d → ℝ) :
    ose α (heisenbergObs U 1 x) = 0 := by
  have h1 : heisenbergObs U 1 x = pauliStringMatrix N (pauliId N) := by
    rw [heisenbergObs_eq, Matrix.mul_one, pauliStringMatrix_pauliId]
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U.eval x).2
  rw [h1, ose_pauliStringMatrix hα]

/-- Unconditional non-degenerate witness for Theorem 1 on $N = 2$ qubits, $d = 2$ tunable
rotations, $\alpha = 1$, and observable $O = Z_0$. -/
theorem witness_theorem_ose_upper_bound :
    ∃ (O : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      O.IsHermitian ∧ O.trace = 0 ∧ O ≠ 0 ∧
      ∃ (U : ParamCircuit 2 2) (x : Fin 2 → ℝ),
        (∀ j, x j ∈ Set.Icc (-Real.pi) Real.pi) ∧
        ose 1 (heisenbergObs U O x) = 2 := by
  let P₀ : PauliString 2 := singleZ 0
  have hP₀ : P₀ ≠ pauliId 2 := by
    intro h
    have h0 := congrFun h 0
    simp [P₀] at h0
  refine ⟨pauliStringMatrix 2 P₀, pauliStringMatrix_isHermitian 2 P₀, ?_, ?_, ?_⟩
  · rw [trace_pauliStringMatrix, ite_eq_right_iff.mpr fun h => absurd h hP₀]
  · intro h0
    have h1 := pauliCoeff_pauliStringMatrix P₀ P₀
    rw [h0, pauliCoeff_zero, ite_eq_left_iff.mpr fun h => absurd rfl h] at h1
    exact zero_ne_one h1
  · exact exists_ose_eq_d_of_pauli (N := 2) (d := 2) le_rfl one_pos hP₀

end Papers.arxiv_2608_02325
