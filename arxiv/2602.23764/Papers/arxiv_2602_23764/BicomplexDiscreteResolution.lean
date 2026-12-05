module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.BicomplexCoherentStates
public import Papers.arxiv_2602_23764.CoherentStateOperators
public import Papers.arxiv_2602_23764.FoxHKernel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bicomplex Ladder Operators, DOOT Relations, and Discrete Resolution of Unity

Formalizes ladder operators, DOOT identities, and discrete Fox–$H$ resolution of unity from
Section 4 of Bera, Das, and Banerjee (`arXiv:2602.23764v1`, `main.tex` lines
517–552, 651–655) on `Multicomplex ℝ 2` (`Bicomplex`) under standard Lean axioms. Line 538 prints
$\prod_{r=1}^k f_b^{(m,n)}(r)$ instead of $\prod_{r=0}^{k-1} f_b^{(m,n)}(r)$.
-/

public section
noncomputable section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators Nat ComplexOrder ENNReal

namespace Papers.arxiv_2602_23764

private lemma gamma_ne0'' {x : ℝ} (hx : 0 < x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  rw [Complex.Gamma_ofReal]; exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
private abbrev bpμ'' {m : ℕ} (p : Fin 2) (μ : Fin m → Bicomplex) (i : Fin m) : ℂ :=
  bicomplexProj p (μ i)
private abbrev hpM'' {m : ℕ} (p : Fin 2) (M : Fin m → Hyperbolic) (i : Fin m) : ℝ :=
  hyperbolicProj p (M i)
private abbrev hpC'' {m : ℕ} (p : Fin 2) (μ : Fin m → Hyperbolic) (i : Fin m) : ℂ :=
  (hyperbolicProj p (μ i) : ℂ)
private lemma posP'' {k : ℕ} {v : Fin k → Hyperbolic} (hv : ∀ i, IsPosHyperbolic (v i))
    (p : Fin 2) : ∀ i, 0 < hyperbolicProj p (v i) := fun i ↦ by
  have := (isPosHyperbolic_iff (v i)).mp (hv i); fin_cases p <;> [exact this.1; exact this.2]
private lemma hypVec_proj (p : Fin 2) {m : ℕ} (v : Fin m → Hyperbolic) :
    (fun i ↦ bicomplexProj p ((v i : Bicomplex))) = fun i ↦ (hyperbolicProj p (v i) : ℂ) :=
  funext fun i ↦ (Multicomplex.projPerplex_real_coe 1 p (v i)).symm
private lemma delta_pos_upsilon {m n : ℕ} {M : Fin m → Hyperbolic} {N : Fin n → Hyperbolic}
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (p : Fin 2) :
    0 < foxWrightDelta (hpM'' p M) (hpM'' p N) := by
  simp only [hyperbolicStrictLt_iff, map_neg, map_one] at hΥ
  exact (foxWrightDelta_pos_iff _ _).mpr (by fin_cases p <;> [simpa using hΥ.1; simpa using hΥ.2])
private lemma hyp_fw_sum {m n : ℕ} {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (p : Fin 2) (z : ℂ) :
    Summable fun k : ℕ ↦ foxWrightTerm (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) z k :=
  (summable_norm_foxWrightTerm_of_delta_pos (posP'' hM p) (posP'' hN p)
    (foxWrightNumerNonPole_of_pos (posP'' hμ p) (posP'' hM p))
    (foxWrightDenomNonPole_of_pos (posP'' hν p) (posP'' hN p)) (delta_pos_upsilon hΥ p) z).of_norm

/-! ### 1. Bicomplex Ladder Operators, DOOT Relations, and Discrete Resolution of Unity -/
/-- Formal adjoint relation $\mathcal{U}_+ = \mathcal{U}_-^\dagger$ (`main.tex` line 541). -/
theorem bicomplexInner_annihilationApply_eq_creationApply {m n : ℕ}
    {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    {Φ Ψ : BicomplexFockSpace}
    (hΦ : ∀ p : Fin 2, Memℓp (annihilationSeqOp (fun i ↦ (hyperbolicProj p (μ i) : ℂ))
      (fun i ↦ hyperbolicProj p (M i)) (fun j ↦ (hyperbolicProj p (ν j) : ℂ))
      (fun j ↦ hyperbolicProj p (N j)) (bicomplexFockProj p Φ)) 2)
    (hΨ : ∀ p : Fin 2, Memℓp (creationSeqOp (fun i ↦ (hyperbolicProj p (μ i) : ℂ))
      (fun i ↦ hyperbolicProj p (M i)) (fun j ↦ (hyperbolicProj p (ν j) : ℂ))
      (fun j ↦ hyperbolicProj p (N j)) (bicomplexFockProj p Ψ)) 2) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    bicomplexInner (bicomplexAnnihilationApply μB M νB N Φ) Ψ =
      bicomplexInner Φ (bicomplexCreationApply μB M νB N Ψ) := by
  intro μB νB; apply bicomplex_ext <;>
    · simp only [bicomplexProj_inner, bicomplexFockProj_annihilation, bicomplexFockProj_creation,
        μB, νB, ← Multicomplex.projPerplex_real_coe]
      exact inner_annihilationApply_eq_creationApply (posP'' hμ _) (posP'' hν _) (posP'' hM _)
        (posP'' hN _) (hΦ _) (hΨ _)
/-- Formal adjoint relation on Fock basis pairs (`main.tex` line 541). -/
theorem bicomplexInner_annihilationApply_fockPair {m n : ℕ}
    {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (k₁ k₂ l₁ l₂ : ℕ) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    bicomplexInner (bicomplexAnnihilationApply μB M νB N (bicomplexFockPair k₁ k₂))
        (bicomplexFockPair l₁ l₂) =
      bicomplexInner (bicomplexFockPair k₁ k₂)
        (bicomplexCreationApply μB M νB N (bicomplexFockPair l₁ l₂)) := by
  intro μB νB; apply bicomplex_ext <;>
    · simp only [bicomplexProj_inner, bicomplexFockProj_annihilation, bicomplexFockProj_creation,
        bicomplexFockProj_fockPair, ↓reduceIte, one_ne_zero, μB, νB,
        ← Multicomplex.projPerplex_real_coe]
      exact inner_annihilationApply_fockState (posP'' hμ _) (posP'' hν _) (posP'' hM _)
        (posP'' hN _) _ _
/-- Ladder actions, diagonal expectations, and deformed commutator
$[\mathcal{U}_-, \mathcal{U}_+]$ on Fock states. -/
theorem bicomplexLadder_fockState_relations {m n : ℕ} (μ : Fin m → Bicomplex)
    (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k : ℕ) :
    bicomplexAnnihilationApply μ M ν N (bicomplexFockState 0) = 0 ∧
      bicomplexAnnihilationApply μ M ν N (bicomplexFockState (k + 1)) =
        bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic) •_b bicomplexFockState k ∧
      bicomplexCreationApply μ M ν N (bicomplexFockState k) =
        bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic) •_b bicomplexFockState (k + 1) ∧
      bicomplexInner (bicomplexFockState k) (bicomplexAnnihilationApply μ M ν N
          (bicomplexCreationApply μ M ν N (bicomplexFockState k))) =
        (bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic)) ^ 2 ∧
      bicomplexInner (bicomplexFockState (k + 1)) (bicomplexCreationApply μ M ν N
          (bicomplexAnnihilationApply μ M ν N (bicomplexFockState (k + 1)))) =
        (bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic)) ^ 2 ∧
      bicomplexInner (bicomplexFockState 0) (bicomplexCreationApply μ M ν N
          (bicomplexAnnihilationApply μ M ν N (bicomplexFockState 0))) = 0 ∧
      bicomplexAnnihilationApply μ M ν N
          (bicomplexCreationApply μ M ν N (bicomplexFockState (k + 1))) -
        bicomplexCreationApply μ M ν N
          (bicomplexAnnihilationApply μ M ν N (bicomplexFockState (k + 1))) =
        ((bicomplexFoxWrightLadderCoeff μ M ν N (((k + 1 : ℕ) : Hyperbolic))) ^ 2 -
          (bicomplexFoxWrightLadderCoeff μ M ν N (k : Hyperbolic)) ^ 2) •_b
          bicomplexFockState (k + 1) ∧
      bicomplexAnnihilationApply μ M ν N
          (bicomplexCreationApply μ M ν N (bicomplexFockState 0)) -
        bicomplexCreationApply μ M ν N
          (bicomplexAnnihilationApply μ M ν N (bicomplexFockState 0)) =
        (bicomplexFoxWrightLadderCoeff μ M ν N 0) ^ 2 •_b bicomplexFockState 0 :=
  ⟨by apply bicomplexFock_ext <;> simp [annihilation_fockState_zero],
    by apply bicomplexFock_ext <;> simp [annihilation_fockState_succ],
    by apply bicomplexFock_ext <;> simp [creation_fockState],
    by apply bicomplex_ext <;> simp [inner_fockState_annihilation_creation],
    by apply bicomplex_ext <;> simp [inner_fockState_creation_annihilation_succ],
    by apply bicomplex_ext <;> simp,
    by apply bicomplexFock_ext <;> simp [commutator_annihilation_creation_fockState_succ],
    by apply bicomplexFock_ext <;>
      · simp only [bicomplexFockProj_sub, bicomplexFockProj_annihilation,
          bicomplexFockProj_creation, bicomplexFockProj_fockState, bicomplexFockProj_smul,
          bicomplexProj_ladderCoeff, map_pow, map_zero]
        exact commutator_annihilation_creation_fockState_zero _ _ _ _⟩
/-- Annihilation eigenstate theorem $\mathcal{U}_- |m; n; Z\rangle = Z \bullet_b |m; n; Z\rangle$
(`main.tex` line 535). -/
theorem bicomplexAnnihilation_coherentState {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (Z : Bicomplex) :
    bicomplexAnnihilationApply (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N
        (bicomplexFoxWrightCoherentState (fun i ↦ (μ i : Bicomplex)) M
          (fun j ↦ (ν j : Bicomplex)) N Z) =
      Z •_b bicomplexFoxWrightCoherentState (fun i ↦ (μ i : Bicomplex)) M
        (fun j ↦ (ν j : Bicomplex)) N Z := by
  have hmem (p : Fin 2) := memℓp_foxWrightCoherentSeq_of_delta_pos (posP'' hM p) (posP'' hN p)
    (foxWrightNumerNonPole_of_pos (posP'' hμ p) (posP'' hM p))
    (foxWrightDenomNonPole_of_pos (posP'' hν p) (posP'' hN p)) (delta_pos_upsilon hΥ p)
    (bicomplexProj p Z)
  apply bicomplexFock_ext <;>
    · simp only [bicomplexFockProj_annihilation, bicomplexFockProj_coherentState,
        bicomplexFockProj_smul, ← Multicomplex.projPerplex_real_coe]
      exact annihilation_foxWrightCoherentState (posP'' hμ _) (posP'' hν _) (posP'' hM _)
        (posP'' hN _) (bicomplexProj _ Z) (hmem _)
/-- Ground-bra $k$-fold annihilation evaluation. -/
def bicomplexGroundBraAnnihilationIter {m n : ℕ} (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic)
    (ν : Fin n → Bicomplex) (N : Fin n → Hyperbolic) (k : ℕ) (Ψ : BicomplexFockSpace) :
    Bicomplex :=
  ofIdem (((annihilationSeqOp (bpμ'' 0 μ) (hpM'' 0 M) (bpμ'' 0 ν) (hpM'' 0 N))^[k] Ψ.1) 0)
    (((annihilationSeqOp (bpμ'' 1 μ) (hpM'' 1 M) (bpμ'' 1 ν) (hpM'' 1 N))^[k] Ψ.2) 0)
@[simp] theorem bicomplexProj_groundBraAnnihilationIter (p : Fin 2) {m n : ℕ}
    (μ : Fin m → Bicomplex) (M : Fin m → Hyperbolic) (ν : Fin n → Bicomplex)
    (N : Fin n → Hyperbolic) (k : ℕ) (Ψ : BicomplexFockSpace) :
    bicomplexProj p (bicomplexGroundBraAnnihilationIter μ M ν N k Ψ) =
      ((annihilationSeqOp (fun i ↦ bicomplexProj p (μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p (ν j)) (fun j ↦ hyperbolicProj p (N j)))^[k]
        (bicomplexFockProj p Ψ)) 0 := by fin_cases p <;> simp [bicomplexGroundBraAnnihilationIter]
private lemma rho_sqrt_spec {m n : ℕ} {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j)) (p : Fin 2) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      bicomplexProj p (bicomplexFoxWrightParamRho (fun i ↦ (μ i : Bicomplex)) M
        (fun j ↦ (ν j : Bicomplex)) N k) = (r : ℂ) ∧
      bicomplexProj p (bicomplexSqrt (bicomplexFoxWrightParamRho (fun i ↦ (μ i : Bicomplex)) M
        (fun j ↦ (ν j : Bicomplex)) N k)) = (Real.sqrt r : ℂ) ∧
      (Real.sqrt r : ℂ) ≠ 0 ∧ (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  obtain ⟨r, hrp, hr⟩ :=
    foxWrightParamRho_real_pos (posP'' hμ p) (posP'' hν p) (posP'' hM p) (posP'' hN p) k
  have hp : bicomplexProj p (bicomplexFoxWrightParamRho (fun i ↦ (μ i : Bicomplex)) M
      (fun j ↦ (ν j : Bicomplex)) N k) = (r : ℂ) := by
    rw [bicomplexProj_paramRho, hypVec_proj p μ, hypVec_proj p ν, hr]
  exact ⟨r, hrp, hp, by rw [bicomplexProj_sqrt, hp, Complex.sqrt_of_nonneg (by simpa using hrp.le),
    Complex.ofReal_re], Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrp).ne',
    by rw [← ofReal_mul, Real.mul_self_sqrt hrp.le]⟩
/-- Generation of Fock kets and bras from $|0\rangle$ via $(\mathcal{U}_+)^k$ and
$(\mathcal{U}_-)^k$ (`\label{eq:csb}`, 0-indexed product $\prod_{r=0}^{k-1} f_b^{(m,n)}(r)$). -/
theorem bicomplexCreation_iter_fockState_zero {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j)) (k : ℕ)
    (Ψ : BicomplexFockSpace) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    (bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0) =
        (∏ r ∈ Finset.range k, bicomplexFoxWrightLadderCoeff μB M νB N (r : Hyperbolic)) •_b
          bicomplexFockState k ∧
      (bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0) =
        bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k) •_b bicomplexFockState k ∧
      bicomplexFockState k =
        bicomplexDiv 1 (bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k)) •_b
          ((bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0)) ∧
      bicomplexInner (bicomplexFockState k) Ψ =
        bicomplexDiv 1 (bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k)) *
          bicomplexGroundBraAnnihilationIter μB M νB N k Ψ := by
  intro μB νB
  have hprod : (bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0) =
      (∏ r ∈ Finset.range k, bicomplexFoxWrightLadderCoeff μB M νB N (r : Hyperbolic)) •_b
        bicomplexFockState k := by
    induction k with | zero => simp | succ s ih =>
      rw [Function.iterate_succ_apply', ih, (bicomplexLadder_smul μB M νB N _ _).2,
        (bicomplexLadder_fockState_relations μB M νB N s).2.2.1, ← bicomplexFockSMul_mul,
        Finset.prod_range_succ, mul_comm]
  have hiter_proj (p : Fin 2) : ∀ (s : ℕ) (Ω : BicomplexFockSpace),
      bicomplexFockProj p ((bicomplexCreationApply μB M νB N)^[s] Ω) =
        (creationApply (bpμ'' p μB) (hpM'' p M) (bpμ'' p νB) (hpM'' p N))^[s]
          (bicomplexFockProj p Ω) := by
    intro s; induction s with
    | zero => intro Ω; rfl
    | succ s ih =>
      intro Ω
      simp only [Function.iterate_succ_apply', bicomplexFockProj_creation]
      rw [ih _]
  have hsqrt : (bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0) =
      bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k) •_b bicomplexFockState k := by
    have h1 (p : Fin 2) :
        bicomplexFockProj p ((bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0)) =
          bicomplexFockProj p
            (bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k) •_b
              bicomplexFockState k) := by
      rw [hiter_proj p k (bicomplexFockState 0), bicomplexFockProj_fockState]
      have hμp := hypVec_proj p μ
      have hνp := hypVec_proj p ν
      change (creationApply (fun i ↦ bicomplexProj p ↑(μ i)) (fun i ↦ hyperbolicProj p (M i))
        (fun j ↦ bicomplexProj p ↑(ν j)) (fun j ↦ hyperbolicProj p (N j)))^[k]
          (fockState 0) = _
      rw [hμp, hνp,
        creation_iter_fockState_zero (posP'' hμ p) (posP'' hν p) (posP'' hM p) (posP'' hN p) k]
      simp [bicomplexFockProj_smul, bicomplexProj_sqrt, bicomplexProj_paramRho, μB, νB, hμp, hνp]
    exact bicomplexFock_ext (h1 0) (h1 1)
  have hinv : bicomplexDiv 1 (bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k)) *
      bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k) = 1 := by
    apply bicomplex_ext <;>
      · obtain ⟨_, _, _, hsq, hne, _⟩ := rho_sqrt_spec hμ hν hM hN _ k
        simp only [map_mul, bicomplexProj_div, map_one, μB,
          νB]; rw [hsq]; exact one_div_mul_cancel hne
  have hann_zero (p : Fin 2) (s : ℕ) (x : ℕ → ℂ) :
      ((annihilationSeqOp (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N))^[s] x) 0 =
        Complex.sqrt (foxWrightParamRho (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) s) *
          x s := by
    induction s generalizing x with
    | zero => rw [foxWrightParamRho_zero (fun i ↦ gamma_ne0'' (posP'' hμ p i))
        (fun j ↦ gamma_ne0'' (posP'' hν p j))]; simp
    | succ r ih =>
      obtain ⟨rs, hrs, h1⟩ := foxWrightParamRho_real_pos (posP'' hμ p) (posP'' hν p)
        (posP'' hM p) (posP'' hN p) r
      obtain ⟨us, hus, h2⟩ := foxWrightLadderCoeff_real_pos (posP'' hμ p) (posP'' hν p)
        (posP'' hM p) (posP'' hN p) (Nat.cast_nonneg r)
      have hru : (0 : ℂ) ≤ ((rs * us ^ 2 : ℝ) : ℂ) := by
        have h0 : 0 ≤ rs * us ^ 2 := mul_nonneg hrs.le (sq_nonneg us)
        generalize rs * us ^ 2 = w at h0 ⊢
        simpa using h0
      rw [Function.iterate_succ_apply, ih, annihilationSeqOp_def, foxWrightParamRho_succ
        (foxWrightNumerNonPole_of_pos (posP'' hμ p) (posP'' hM p))
        (foxWrightDenomNonPole_of_pos (posP'' hν p) (posP'' hN p)) r, h1, h2,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.sqrt_of_nonneg (by simpa using hrs.le),
        Complex.sqrt_of_nonneg hru,
        Complex.ofReal_re, Complex.ofReal_re, Real.sqrt_mul hrs.le, Real.sqrt_sq hus.le]
      push_cast; ring
  have hbra (p : Fin 2) : bicomplexProj p (bicomplexInner (bicomplexFockState k) Ψ) =
      bicomplexProj p (bicomplexDiv 1 (bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k)) *
        bicomplexGroundBraAnnihilationIter μB M νB N k Ψ) := by
    obtain ⟨rp, hrp_pos, hrp, hsqp, hnep, _⟩ := rho_sqrt_spec hμ hν hM hN p k
    have hρp : foxWrightParamRho (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) k = (rp : ℂ) := by
      rw [bicomplexProj_paramRho, hypVec_proj p μ, hypVec_proj p ν] at hrp; exact hrp
    rw [bicomplexProj_inner, bicomplexFockProj_fockState,
      show fockState k = lp.single 2 k 1 from rfl, lp.inner_single_left, RCLike.inner_apply',
      map_one, one_mul, map_mul, bicomplexProj_div, map_one,
      bicomplexProj_groundBraAnnihilationIter, hsqp, hypVec_proj p μ, hypVec_proj p ν,
      hann_zero p k, hρp, Complex.sqrt_of_nonneg (by simpa using hrp_pos.le), Complex.ofReal_re]
    field_simp [hnep]
  exact ⟨hprod, hsqrt, by rw [hsqrt, ← bicomplexFockSMul_mul, hinv, bicomplexFockSMul_one],
    bicomplex_ext (hbra 0) (hbra 1)⟩
/-- **Counterexample to Printed 1-Indexed Product (`main.tex` line 538)**: at $k = 1, m = n = 1$,
$\mu_1 = 1, \nu_1 = 2, M_1 = N_1 = 1$, $(\mathcal{U}_+)^1 |0\rangle = \sqrt{2} \bullet_b |1\rangle
\neq \sqrt{3} \bullet_b |1\rangle$. -/
theorem bicomplexCreation_iter_zero_ne_printed_prod_Icc :
    let μ : Fin 1 → Hyperbolic := ![1]
    let M : Fin 1 → Hyperbolic := ![1]
    let ν : Fin 1 → Hyperbolic := ![2]
    let N : Fin 1 → Hyperbolic := ![1]
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    (∀ i, IsPosHyperbolic (μ i)) ∧ (∀ j, IsPosHyperbolic (ν j)) ∧
      (∀ i, IsPosHyperbolic (M i)) ∧ (∀ j, IsPosHyperbolic (N j)) ∧
      ((-1 : Hyperbolic) <_h bicomplexUpsilon M N) ∧
      (bicomplexCreationApply μB M νB N)^[1] (bicomplexFockState 0) ≠
        (∏ r ∈ Finset.Icc (1 : ℕ) 1, bicomplexFoxWrightLadderCoeff μB M νB N (r : Hyperbolic)) •_b
          bicomplexFockState 1 := by
  intro μ M ν N μB νB
  have h2eq : (2 : Hyperbolic) = hyperbolicOfIdem 2 2 := by
    apply hyperbolic_ext <;> · rw [show (2 : Hyperbolic) = 1 + 1 by norm_num]; simp; norm_num
  have h1 : ∀ i : Fin 1, IsPosHyperbolic (![(1 : Hyperbolic)] i) := fun i ↦ by fin_cases i; simp
  have h2 : ∀ j : Fin 1, IsPosHyperbolic (![(2 : Hyperbolic)] j) := fun j ↦ by
    fin_cases j; change IsPosHyperbolic (2 : Hyperbolic); rw [h2eq]; simp
  have hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M M := by
    rw [hyperbolicStrictLt_iff]; simp [foxWrightUpsilon_def]
  refine ⟨h1, h2, h1, h1, hΥ, ?_⟩
  rw [(bicomplexCreation_iter_fockState_zero h1 h2 h1 h1 1 0).1]
  simp only [Finset.range_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_zero, Nat.cast_one]
  intro heq
  have hfst := congrArg (fun Ψ ↦ bicomplexProj 0 (bicomplexInner (bicomplexFockState 1) Ψ)) heq
  simp only [(bicomplexInner_smul_right_and_add _ (bicomplexFockState 1) 0 _ 0).1,
    bicomplexInner_fockState, ↓reduceIte, mul_one, bicomplexProj_ladderCoeff, map_zero,
    map_one] at hfst
  have hν0 : bpμ'' 0 νB 0 = 2 := by
    change bicomplexProj 0 ((2 : Hyperbolic) : Bicomplex) = 2
    rw [h2eq, coe_hyperbolicOfIdem, bicomplexProj_zero_ofIdem]; norm_num
  have hf_eq (s : ℝ) : foxWrightLadderCoeff (bpμ'' 0 μB) (hpM'' 0 M) (bpμ'' 0 νB) (hpM'' 0 N) s =
      Complex.sqrt (((Complex.Gamma (1 + (s : ℂ)) * Complex.Gamma (2 + ((s : ℂ) + 1))) /
        (Complex.Gamma (1 + ((s : ℂ) + 1)) * Complex.Gamma (2 + (s : ℂ)))) * ((s : ℂ) + 1)) := by
    have hl : foxWrightLadderCoeff (bpμ'' 0 μB) (hpM'' 0 M) (bpμ'' 0 νB) (hpM'' 0 N) s =
      Complex.sqrt _ := rfl
    simp only [Fin.prod_univ_one, hν0, show bpμ'' 0 μB 0 = 1 by simp [bpμ'', μB, μ],
      show hpM'' 0 M 0 = 1 by simp [hpM'', M], show hpM'' 0 N 0 = 1 by simp [hpM'', N],
      ofReal_one, mul_one] at hl; exact hl
  have hfst' : foxWrightLadderCoeff (bpμ'' 0 μB) (hpM'' 0 M) (bpμ'' 0 νB) (hpM'' 0 N) 0 =
      foxWrightLadderCoeff (bpμ'' 0 μB) (hpM'' 0 M) (bpμ'' 0 νB) (hpM'' 0 N) 1 := hfst
  have hG (k : ℕ) : Complex.Gamma ((k + 1 : ℕ) : ℂ) = (k ! : ℂ) := by
    push_cast; exact Complex.Gamma_nat_eq_factorial k
  have hv0 : Complex.Gamma (1 + (0 : ℂ)) * Complex.Gamma (2 + (0 + 1)) /
      (Complex.Gamma (1 + (0 + 1)) * Complex.Gamma (2 + 0)) * (0 + 1) = (2 : ℝ) := by
    simp only [add_zero, zero_add]
    rw [show (1 : ℂ) + 1 = ((1 + 1 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) + 1 = ((2 + 1 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) = ((1 + 1 : ℕ) : ℂ) by norm_num]
    simp only [Complex.Gamma_one, hG, Nat.factorial]
    norm_num
  have hv1 : Complex.Gamma (1 + (1 : ℂ)) * Complex.Gamma (2 + (1 + 1)) /
      (Complex.Gamma (1 + (1 + 1)) * Complex.Gamma (2 + 1)) * (1 + 1) = (3 : ℝ) := by
    rw [show (1 : ℂ) + (1 : ℂ) = ((1 + 1 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) + ((1 + 1 : ℕ) : ℂ) = ((3 + 1 : ℕ) : ℂ) by norm_num,
      show (1 : ℂ) + ((1 + 1 : ℕ) : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) + (1 : ℂ) = ((2 + 1 : ℕ) : ℂ) by norm_num]
    simp only [hG, Nat.factorial]
    norm_num
  rw [hf_eq 0, hf_eq 1, ofReal_zero, ofReal_one, hv0, hv1,
    Complex.sqrt_of_nonneg (by norm_num), Complex.sqrt_of_nonneg (by norm_num)] at hfst'
  have hre := congrArg Complex.re hfst'
  simp only [Complex.ofReal_re] at hre
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hre
  norm_num at hsq
private lemma div_rho_alg {m n : ℕ} {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j)) (k : ℕ) :
    let ρ := bicomplexFoxWrightParamRho (fun i ↦ (μ i : Bicomplex)) M
      (fun j ↦ (ν j : Bicomplex)) N k
    (∀ A B, bicomplexDiv 1 ρ * (bicomplexSqrt ρ * A) * B =
      A * (bicomplexDiv 1 (bicomplexSqrt ρ) * B))
    ∧ (∀ Nz Zk, bicomplexDiv 1 Nz * bicomplexDiv 1 ρ * Zk * bicomplexSqrt ρ =
        bicomplexDiv Zk (Nz * bicomplexSqrt ρ))
    ∧ (∀ {Nz}, (∀ p : Fin 2, (starRingEnd ℂ) (bicomplexProj p Nz) = bicomplexProj p Nz) →
        ∀ Z B, bicomplexDiv 1 Nz * bicomplexDiv 1 ρ * (Multicomplex.totalConj ℝ 2 Z) ^ k * B =
          Multicomplex.totalConj ℝ 2 (bicomplexDiv (Z ^ k) (Nz * bicomplexSqrt ρ)) *
            (bicomplexDiv 1 (bicomplexSqrt ρ) * B)) := by
  intro ρ; refine ⟨fun A B ↦ ?_, fun Nz Zk ↦ ?_, fun hNz Z B ↦ ?_⟩ <;> apply bicomplex_ext <;>
    · obtain ⟨_, _, hr, hsq, hne, hmul⟩ := rho_sqrt_spec hμ hν hM hN _ k
      simp only [map_mul, (bicomplexProj_conj_and_norm_sq _ _).1, bicomplexProj_div, map_pow,
        map_one, star_div₀, star_mul, star_pow, Complex.star_def, ρ]
      try rw [hNz _]
      rw [hr, hsq]
      try rw [Complex.conj_ofReal]
      rw [← hmul]; field_simp [hne]
/-- Discrete DOOT ground-state identity, ket/bra coherent-state expansions, and Fock
completeness. -/
theorem bicomplex_doot_identities {m n : ℕ} {μ M : Fin m → Hyperbolic} {ν N : Fin n → Hyperbolic}
    (hμ : ∀ i, IsPosHyperbolic (μ i)) (hν : ∀ j, IsPosHyperbolic (ν j))
    (hM : ∀ i, IsPosHyperbolic (M i)) (hN : ∀ j, IsPosHyperbolic (N j))
    (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N) (Z : Bicomplex) (Φ Ψ : BicomplexFockSpace) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    let Nz := bicomplexSqrt (bicomplexFoxWrightNormFactor μB M νB N
      (((hyperbolicNorm Z : Hyperbolic) : Bicomplex) ^ 2))
    (∑' k : ℕ, bicomplexDiv 1 (bicomplexFoxWrightParamRho μB M νB N k) •_b
        ((bicomplexCreationApply μB M νB N ∘ bicomplexAnnihilationApply μB M νB N)^[k]
          (bicomplexFockState 0)) = bicomplexFockState 0) ∧
    (∑' k : ℕ, bicomplexDiv 1 (bicomplexFoxWrightParamRho μB M νB N k) *
        bicomplexInner Φ ((bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0)) *
        bicomplexGroundBraAnnihilationIter μB M νB N k Ψ = bicomplexInner Φ Ψ) ∧
    HasSum (fun k : ℕ ↦ bicomplexDiv 1 Nz •_b
        (bicomplexDiv 1 (bicomplexFoxWrightParamRho μB M νB N k) •_b
          ((fun Ω ↦ Z •_b bicomplexCreationApply μB M νB N Ω)^[k] (bicomplexFockState 0))))
      (bicomplexFoxWrightCoherentState μB M νB N Z) ∧
    HasSum (fun k : ℕ ↦ bicomplexDiv 1 Nz *
        bicomplexDiv 1 (bicomplexFoxWrightParamRho μB M νB N k) *
        (Multicomplex.totalConj ℝ 2 Z) ^ k * bicomplexGroundBraAnnihilationIter μB M νB N k Ψ)
      (bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N Z) Ψ) := by
  intro μB νB Nz
  have hnum (p : Fin 2) : FoxWrightNumerNonPole (bpμ'' p μB) (hpM'' p M) := by
    rw [show bpμ'' p μB = fun i ↦ (hyperbolicProj p (μ i) : ℂ) from hypVec_proj p μ]
    exact foxWrightNumerNonPole_of_pos (posP'' hμ p) (posP'' hM p)
  have hden (p : Fin 2) : FoxWrightDenomNonPole (bpμ'' p νB) (hpM'' p N) := by
    rw [show bpμ'' p νB = fun j ↦ (hyperbolicProj p (ν j) : ℂ) from hypVec_proj p ν]
    exact foxWrightDenomNonPole_of_pos (posP'' hν p) (posP'' hN p)
  have hiter_z (k : ℕ) : (fun Ω ↦ Z •_b bicomplexCreationApply μB M νB N Ω)^[k]
      (bicomplexFockState 0) =
      Z ^ k •_b ((bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0)) := by
    induction k with | zero => simp | succ s ih =>
      rw [Function.iterate_succ_apply', ih, (bicomplexLadder_smul μB M νB N _ _).2,
        ← bicomplexFockSMul_mul, ← pow_succ', Function.iterate_succ_apply']
  have hterm_eq (k : ℕ) : bicomplexDiv 1 Nz •_b (bicomplexDiv 1
        (bicomplexFoxWrightParamRho μB M νB N k) •_b
          ((fun Ω ↦ Z •_b bicomplexCreationApply μB M νB N Ω)^[k] (bicomplexFockState 0))) =
      bicomplexDiv (Z ^ k) (Nz * bicomplexSqrt (bicomplexFoxWrightParamRho μB M νB N k)) •_b
        bicomplexFockState k := by
    rw [hiter_z k, (bicomplexCreation_iter_fockState_zero hμ hν hM hN k Ψ).2.1,
      ← bicomplexFockSMul_mul, ← bicomplexFockSMul_mul, ← bicomplexFockSMul_mul]
    congr 1; exact (div_rho_alg hμ hν hM hN k).2.1 Nz (Z ^ k)
  have hket : HasSum (fun k : ℕ ↦ bicomplexDiv 1 Nz •_b (bicomplexDiv 1
        (bicomplexFoxWrightParamRho μB M νB N k) •_b
          ((fun Ω ↦ Z •_b bicomplexCreationApply μB M νB N Ω)^[k] (bicomplexFockState 0))))
      (bicomplexFoxWrightCoherentState μB M νB N Z) := by
    simp_rw [hterm_eq]; exact hasSum_bicomplexFoxWrightCoherentState hM hN hnum hden hΥ Z
  refine ⟨?_, ?_, hket, ?_⟩
  · rw [tsum_eq_single 0, (bicomplexFoxWrightParamRho_recurrence_and_prod hnum hden 0).2.1,
      show bicomplexDiv 1 1 =
        (1 : Bicomplex) by apply bicomplex_ext <;> simp, bicomplexFockSMul_one]
    · rfl
    · intro k hk; obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hann0 : bicomplexAnnihilationApply μB M νB N 0 = 0 := by
        apply bicomplexFock_ext <;> simp [bicomplexFockProj_zero, bicomplexFockProj_one]
      have hcre0 : bicomplexCreationApply μB M νB N 0 = 0 := by
        apply bicomplexFock_ext <;> simp [bicomplexFockProj_zero, bicomplexFockProj_one]
      have h0 (r : ℕ) : (bicomplexCreationApply μB M νB N ∘
          bicomplexAnnihilationApply μB M νB N)^[r] 0 = 0 := by
        induction r with | zero => rfl | succ r ih =>
          rw [Function.iterate_succ_apply', ih, Function.comp_apply, hann0, hcre0]
      rw [Function.iterate_succ_apply, Function.comp_apply,
        (bicomplexLadder_fockState_relations μB M νB N 0).1, hcre0, h0,
        bicomplexFockSMul_zero_right]
  · have hterm_inner (k : ℕ) : bicomplexDiv 1 (bicomplexFoxWrightParamRho μB M νB N k) *
        bicomplexInner Φ ((bicomplexCreationApply μB M νB N)^[k] (bicomplexFockState 0)) *
        bicomplexGroundBraAnnihilationIter μB M νB N k Ψ =
        bicomplexInner Φ (bicomplexFockState k) * bicomplexInner (bicomplexFockState k) Ψ := by
      rw [(bicomplexCreation_iter_fockState_zero hμ hν hM hN k Ψ).2.1,
        (bicomplexCreation_iter_fockState_zero hμ hν hM hN k Ψ).2.2.2,
        (bicomplexInner_smul_right_and_add _ Φ 0 _ 0).1]
      exact (div_rho_alg hμ hν hM hN k).1 _ _
    simp_rw [hterm_inner]
    exact (hasSum_bicomplexFockState_proj Φ Ψ).tsum_eq
  · have hin (p : Fin 2) {f : ℕ → FockSpace} {x : FockSpace} (hx : HasSum f x) :
        HasSum (fun k ↦ inner ℂ (f k) (bicomplexFockProj p Ψ))
          (inner ℂ x (bicomplexFockProj p Ψ)) := by
      simpa [inner_conj_symm] using Complex.conjCLE.toContinuousLinearMap.hasSum
        ((innerSL ℂ (bicomplexFockProj p Ψ)).hasSum hx)
    have hbra_adj : HasSum (fun k ↦ bicomplexInner (bicomplexDiv 1 Nz •_b (bicomplexDiv 1
          (bicomplexFoxWrightParamRho μB M νB N k) •_b
            ((fun Ω ↦ Z •_b bicomplexCreationApply μB M νB N Ω)^[k] (bicomplexFockState 0)))) Ψ)
        (bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N Z) Ψ) := by
      rw [hasSum_bicomplex_iff]
      have h0 := hin 0 ((ContinuousLinearMap.fst ℝ FockSpace FockSpace).hasSum hket)
      have h1 := hin 1 ((ContinuousLinearMap.snd ℝ FockSpace FockSpace).hasSum hket)
      simp only [bicomplexProj_inner, bicomplexFockProj_zero, bicomplexFockProj_one] at h0 h1 ⊢
      exact ⟨h0, h1⟩
    have hNz_real (p : Fin 2) : (starRingEnd ℂ) (bicomplexProj p Nz) = bicomplexProj p Nz := by
      obtain ⟨Np, hNp_pos, hNp⟩ := foxWrightNormFactor_real_pos (posP'' hμ p) (posP'' hν p)
        (posP'' hM p) (posP'' hN p) (sq_nonneg ‖bicomplexProj p Z‖) (hyp_fw_sum hμ hν hM hN hΥ p _)
      have hsqrt_np : Complex.sqrt (Np : ℂ) = (Real.sqrt Np : ℂ) := by
        rw [Complex.sqrt_of_nonneg (by simp [hNp_pos.le]), Complex.ofReal_re]
      have hproj_Nz : bicomplexProj p Nz = (Real.sqrt Np : ℂ) := by
        dsimp only [Nz, μB, νB]
        simp only [bicomplexProj_sqrt, bicomplexProj_normFactor, map_pow,
          ← Multicomplex.projPerplex_real_coe, Multicomplex.projPerplex_mplexNorm, ← ofReal_pow]
        exact (congrArg Complex.sqrt hNp).trans hsqrt_np
      rw [hproj_Nz, Complex.conj_ofReal]
    exact hbra_adj.congr_fun fun k ↦ by
      rw [hterm_eq k, bicomplexInner_smul_left,
        (bicomplexCreation_iter_fockState_zero hμ hν hM hN k Ψ).2.2.2]
      exact (div_rho_alg hμ hν hM hN k).2.2 hNz_real Z _
/-- Factorization of `bicomplexFoxWrightDiscreteWeight` into ${}_m\Psi_n(|Z|_h^2)$ times the
componentwise Fox $H$-function (`\label{eq:c4sf}`, lines 653–655). -/
theorem bicomplexFoxWrightDiscreteWeight_eq_psi_mul_foxH {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    bicomplexFoxWrightDiscreteWeight (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N
        r₁ r₂ =
      bicomplexFoxWright (fun i ↦ (μ i : Bicomplex)) M (fun j ↦ (ν j : Bicomplex)) N
          (hyperbolicOfIdem r₁ r₂ : Bicomplex) *
        ofIdem
          (Hypergeometric.foxHReal (n + 1) 0
            (fun i ↦ ((hyperbolicProj 0 (μ i) - hyperbolicProj 0 (M i) : ℝ) : ℂ))
            (fun i ↦ hyperbolicProj 0 (M i))
            (Fin.cons 0 fun j ↦ ((hyperbolicProj 0 (ν j) - hyperbolicProj 0 (N j) : ℝ) : ℂ))
            (Fin.cons 1 fun j ↦ hyperbolicProj 0 (N j))
            (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 0 (ν j))
              (fun j ↦ hyperbolicProj 0 (N j))) r₁)
          (Hypergeometric.foxHReal (n + 1) 0
            (fun i ↦ ((hyperbolicProj 1 (μ i) - hyperbolicProj 1 (M i) : ℝ) : ℂ))
            (fun i ↦ hyperbolicProj 1 (M i))
            (Fin.cons 0 fun j ↦ ((hyperbolicProj 1 (ν j) - hyperbolicProj 1 (N j) : ℝ) : ℂ))
            (Fin.cons 1 fun j ↦ hyperbolicProj 1 (N j))
            (foxWrightKernelAbscissa (fun j ↦ hyperbolicProj 1 (ν j))
              (fun j ↦ hyperbolicProj 1 (N j))) r₂) := by
  have hp (p : Fin 2) (r : ℝ) (hr : 0 < r) :
      (foxWrightDiscreteWeight (hpM'' p μ) (hpM'' p M) (hpM'' p ν) (hpM'' p N) r : ℂ) =
      foxWright (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) (r : ℂ) *
        Hypergeometric.foxHReal (n + 1) 0
          (fun i ↦ ((hyperbolicProj p (μ i) - hyperbolicProj p (M i) : ℝ) : ℂ)) (hpM'' p M)
          (Fin.cons 0 fun j ↦ ((hyperbolicProj p (ν j) - hyperbolicProj p (N j) : ℝ) : ℂ))
          (Fin.cons 1 fun j ↦ hyperbolicProj p (N j))
          (foxWrightKernelAbscissa (hpM'' p ν) (hpM'' p N)) r := by
    obtain ⟨Np, _, hNp⟩ := foxWrightNormFactor_real_pos (posP'' hμ p) (posP'' hν p) (posP'' hM p)
      (posP'' hN p) hr.le (hyp_fw_sum hμ hν hM hN hΥ p _)
    rw [foxWrightDiscreteWeight_apply, ofReal_mul, show ((foxWright (hpC'' p μ) (hpM'' p M)
        (hpC'' p ν) (hpM'' p N) (r : ℂ)).re : ℂ) =
        foxWright (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) (r : ℂ) by
      have hca : (∏ i : Fin m, Complex.Gamma (hpC'' p μ i)) =
          ((∏ i : Fin m, Real.Gamma (hpM'' p μ i) : ℝ) : ℂ) := by
        simp only [hpC'', hpM'', Complex.Gamma_ofReal, ofReal_prod]
      have hcb : (∏ j : Fin n, Complex.Gamma (hpC'' p ν j)) =
          ((∏ j : Fin n, Real.Gamma (hpM'' p ν j) : ℝ) : ℂ) := by
        simp only [hpC'', hpM'', Complex.Gamma_ofReal, ofReal_prod]
      have hca_ne : (∏ i : Fin m, Complex.Gamma (hpC'' p μ i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ gamma_ne0'' (posP'' hμ p i)
      have hcb_ne : (∏ j : Fin n, Complex.Gamma (hpC'' p ν j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ gamma_ne0'' (posP'' hν p j)
      have hfw : foxWright (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) (r : ℂ) =
          ((Np * ((∏ i, Real.Gamma (hpM'' p μ i)) / ∏ j, Real.Gamma (hpM'' p ν j)) : ℝ) : ℂ) := by
        rw [foxWrightNormFactor_def] at hNp
        change ((∏ j, Complex.Gamma (hpC'' p ν j)) / (∏ i, Complex.Gamma (hpC'' p μ i))) *
            foxWright (hpC'' p μ) (hpM'' p M) (hpC'' p ν) (hpM'' p N) (r : ℂ) = (Np : ℂ) at hNp
        rw [ofReal_mul, ofReal_div, ← hca, ← hcb, ← hNp]
        field_simp [hca_ne, hcb_ne]
      rw [hfw, Complex.ofReal_re],
      ofReal_foxWrightHKernel _ _ _ _ hr]
  apply bicomplex_ext
  · simp only [bicomplexProj_discreteWeight, ↓reduceIte, map_mul, bicomplexProj_foxWright,
      coe_hyperbolicOfIdem, bicomplexProj_zero_ofIdem,
      fun i ↦ (Multicomplex.projPerplex_real_coe 1 0 (μ i)).symm,
      fun j ↦ (Multicomplex.projPerplex_real_coe 1 0 (ν j)).symm, Complex.ofReal_re]
    exact hp 0 r₁ hr₁
  · simp only [bicomplexProj_discreteWeight, one_ne_zero, ↓reduceIte, map_mul,
      bicomplexProj_foxWright, coe_hyperbolicOfIdem, bicomplexProj_one_ofIdem,
      fun i ↦ (Multicomplex.projPerplex_real_coe 1 1 (μ i)).symm,
      fun j ↦ (Multicomplex.projPerplex_real_coe 1 1 (ν j)).symm, Complex.ofReal_re]
    exact hp 1 r₂ hr₂
/-- Unconditional Bicomplex Discrete Resolution of Unity. -/
theorem bicomplex_resolution_of_unity_fock_foxH {m n : ℕ} {μ M : Fin m → Hyperbolic}
    {ν N : Fin n → Hyperbolic} (hμ : ∀ i, IsPosHyperbolic (μ i))
    (hν : ∀ j, IsPosHyperbolic (ν j)) (hM : ∀ i, IsPosHyperbolic (M i))
    (hN : ∀ j, IsPosHyperbolic (N j)) (hΥ : (-1 : Hyperbolic) <_h bicomplexUpsilon M N)
    (k₁ k₂ l₁ l₂ : ℕ) :
    let μB := fun i ↦ (μ i : Bicomplex)
    let νB := fun j ↦ (ν j : Bicomplex)
    ofIdem
        (∫ r₁ : ℝ in Set.Ioi 0, ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 0
          (bicomplexInner (bicomplexFockPair k₁ k₂)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0))
              (bicomplexFockPair l₁ l₂) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N r₁ 1)))
        (∫ r₂ : ℝ in Set.Ioi 0, ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 1
          (bicomplexInner (bicomplexFockPair k₁ k₂)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂))
              (bicomplexFockPair l₁ l₂) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N 1 r₂))) =
      ofIdem (if k₁ = l₁ then 1 else 0) (if k₂ = l₂ then 1 else 0) ∧
    (k₁ = k₂ → l₁ = l₂ →
      ofIdem
        (∫ r₁ : ℝ in Set.Ioi 0, ∫ θ₁ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 0
          (bicomplexInner (bicomplexFockState k₁)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar r₁ 1 θ₁ 0))
              (bicomplexFockState l₁) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N r₁ 1)))
        (∫ r₂ : ℝ in Set.Ioi 0, ∫ θ₂ : ℝ in (0 : ℝ)..(2 * Real.pi), bicomplexProj 1
          (bicomplexInner (bicomplexFockState k₁)
            (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂)) *
            bicomplexInner (bicomplexFoxWrightCoherentState μB M νB N (bicomplexPolar 1 r₂ 0 θ₂))
              (bicomplexFockState l₁) *
            ((1 / (2 * Real.pi : ℂ)) • bicomplexFoxWrightDiscreteWeight μB M νB N 1 r₂))) =
        if k₁ = l₁ then 1 else 0) := by
  intro μB νB
  have hcomp (p : Fin 2) (kp lp : ℕ) := resolution_of_unity_fock_foxH (posP'' hμ p) (posP'' hν p)
    (posP'' hM p) (posP'' hN p) (delta_pos_upsilon hΥ p) kp lp
  have hdiag : ofIdem (if k₁ = l₁ then (1 : ℂ) else 0) (if k₁ = l₁ then 1 else 0) =
      if k₁ = l₁ then (1 : Bicomplex) else 0 := by split_ifs <;> apply bicomplex_ext <;> simp
  refine ⟨by simp only [map_mul, bicomplexProj_inner, bicomplexFockProj_fockPair,
      bicomplexFockProj_coherentState, bicomplexProj_polar, ↓reduceIte, one_ne_zero, map_smul,
      bicomplexProj_discreteWeight, smul_eq_mul, μB, νB, ← Multicomplex.projPerplex_real_coe,
      Complex.ofReal_re, hcomp 0 k₁ l₁, hcomp 1 k₂ l₂], fun hk hl ↦ ?_⟩
  subst hk hl; rw [← hdiag]
  simp only [bicomplexFockState_def, map_mul, bicomplexProj_inner, bicomplexFockProj_fockPair,
    bicomplexFockProj_coherentState, bicomplexProj_polar, ↓reduceIte, one_ne_zero, map_smul,
    bicomplexProj_discreteWeight, smul_eq_mul, μB, νB, ← Multicomplex.projPerplex_real_coe,
    Complex.ofReal_re, hcomp 0 k₁ l₁, hcomp 1 k₁ l₁]

end Papers.arxiv_2602_23764
