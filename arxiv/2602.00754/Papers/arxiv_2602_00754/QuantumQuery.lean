module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Sai Soumya
   Nalli, Manaswi Paraashar, Karthikeya Polisetty, Jayalal Sarma, Nitin Saurabh, "Bounds for
   Hardness Condensation in the Query Model", arXiv:2602.00754,
   https://arxiv.org/abs/2602.00754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
public import Papers.arxiv_2602_00754.Measures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Query Complexity (`defi:qdt`, `fact:q-r-d-relations`, `lem:adeg-q`)

This module formalizes the bit-oracle quantum query model from Definition `defi:qdt` of
arXiv:2602.00754 ("Bounds for Hardness Condensation in the Query Model"), together with:

* `Papers.arxiv_2602_00754.quantumQueryComplexity`: `Q_ε(f)`, with
  `boundedErrorQuantumComplexity` (`Q(f) = Q_{1/3}(f)`) and `exactQuantumComplexity`
  (`Q_E(f) = Q_0(f)`).
* `Papers.arxiv_2602_00754.q_r_d_relations`: `Q(f) ≤ R(f) ≤ R₀(f) ≤ D(f)` and
  `Q(f) ≤ Q_E(f) ≤ D(f)` (`fact:q-r-d-relations`), proved via reversible simulation of
  deterministic and randomized decision trees.
* `Papers.arxiv_2602_00754.adeg_deg_d_relations`: `adeg(f) ≤ deg(f) ≤ D(f)` and
  `adeg(f) ≤ R(f)` (`fact:adeg-deg-d-relations`).
* `Papers.arxiv_2602_00754.approxDegree_le_two_mul_quantumQueryComplexity` and
  `Papers.arxiv_2602_00754.degree_le_two_mul_exactQuantumComplexity`:
  `adeg(f) ≤ 2 Q(f)` and `deg(f) ≤ 2 Q_E(f)` (`lem:adeg-q`, Beals–Buhrman–Cleve–Mosca–de Wolf).
* `Papers.arxiv_2602_00754.quantumQueryComplexity_comp_fill_le`: restriction monotonicity
  `Q_ε(f|_ρ) ≤ Q_ε(f)`.
-/

public section

open scoped NNReal
open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

/-! ### Bit-oracle quantum query model (`defi:qdt`) -/

section QuantumModel

/-- Basis index type of a quantum query algorithm on `n` input bits with workspace type `W`:
query register `Option (Fin n)` (`none` = no query, `some i` = query `x_i`), target bit `Bool`,
workspace `W`, and rightmost output qubit `Bool`. -/
abbrev QBasis (n : ℕ) (W : Type*) : Type _ :=
  Option (Fin n) × Bool × W × Bool

/-- Hilbert state space `ℂ^{QBasis n W}` of a quantum query algorithm. -/
abbrev QState (n : ℕ) (W : Type*) : Type _ :=
  EuclideanSpace ℂ (QBasis n W)

/-- Basis permutation implementing the standard bit-query oracle
`O_x |some i, b, z, out⟩ = |some i, b ⊕ x_i, z, out⟩`,
`O_x |none, b, z, out⟩ = |none, b, z, out⟩`
(`defi:qdt`). -/
def bitOraclePerm {n : ℕ} {W : Type*} (x : BitString n) : Equiv.Perm (QBasis n W) where
  toFun
    | (some i, b, w, out) => (some i, b ^^ x i, w, out)
    | (none, b, w, out) => (none, b, w, out)
  invFun
    | (some i, b, w, out) => (some i, b ^^ x i, w, out)
    | (none, b, w, out) => (none, b, w, out)
  left_inv
    | (some _, _, _, _) => by simp
    | (none, _, _, _) => rfl
  right_inv
    | (some _, _, _, _) => by simp
    | (none, _, _, _) => rfl

/-- The unitary bit-query oracle `O_x` on `QState n W`. -/
noncomputable def bitOracle {n : ℕ} {W : Type*} [Fintype W] (x : BitString n) :
    QState n W ≃ₗᵢ[ℂ] QState n W :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitOraclePerm x)

/-- State after `t` queries of the quantum algorithm with unitaries `U` starting from `ψ₀` on
input `x`: `U_t O_x U_{t-1} ⋯ O_x U_0 ψ₀` (`defi:qdt`). -/
noncomputable def runQuantum {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → QState n W ≃ₗᵢ[ℂ] QState n W) (ψ₀ : QState n W) (x : BitString n) :
    ℕ → QState n W
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (bitOracle x (runQuantum U ψ₀ x t))

/-- Acceptance probability obtained by measuring the rightmost qubit of `ψ` (`defi:qdt`). -/
noncomputable def acceptProb {n : ℕ} {W : Type*} [Fintype W] (ψ : QState n W) : ℝ :=
  Cslib.Quantum.measureProb ψ (univ.filter fun p : QBasis n W ↦ p.2.2.2 = true)

/-- A `T`-query quantum algorithm over workspace `Fin m` (`m > 0`) starting from `|0⟩` computes `f`
with error at most `ε` (`defi:qdt`). -/
def QuantumComputes {n : ℕ} (f : BooleanFunction n) (ε : ℝ≥0) (T : ℕ) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (U : ℕ → QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)),
    ∀ x : BitString n,
      |acceptProb (runQuantum U
          (Cslib.Quantum.ket (none, false, (⟨0, hm⟩ : Fin m), false)) x T) -
        bitVal ℝ (f x)| ≤ ε

/-- `ε`-error quantum query complexity `Q_ε(f)` (`defi:qdt`). -/
noncomputable def quantumQueryComplexity {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) : ℕ :=
  sInf { T : ℕ | QuantumComputes f ε T }

/-- Bounded-error quantum query complexity `Q(f) = Q_{1/3}(f)` (`defi:qdt`). -/
noncomputable def boundedErrorQuantumComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  quantumQueryComplexity (1 / 3) f

/-- Exact quantum query complexity `Q_E(f) = Q_0(f)` (`defi:qdt`). -/
noncomputable def exactQuantumComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  quantumQueryComplexity 0 f

end QuantumModel

/-! ### Workspace transport and Householder unitaries -/

section UnitaryHelpers

/-- Conjugating a quantum algorithm along a workspace equivalence `e : W₁ ≃ W₂` preserves
acceptance probabilities. -/
private theorem quantumComputes_of_equiv {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {f : BooleanFunction n} {ε : ℝ≥0} {T : ℕ} (w₀ : W)
    (U : ℕ → QState n W ≃ₗᵢ[ℂ] QState n W)
    (hU : ∀ x : BitString n,
      |acceptProb (runQuantum U (Cslib.Quantum.ket (none, false, w₀, false)) x T) -
        bitVal ℝ (f x)| ≤ ε) :
    QuantumComputes f ε T := by
  classical
  let m := Fintype.card W
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨w₀⟩
  let e0 : W ≃ Fin m := Fintype.equivFin W
  -- Adjust `e0` so that `e w₀ = ⟨0, hm⟩`.
  let e : W ≃ Fin m := e0.trans (Equiv.swap (e0 w₀) ⟨0, hm⟩)
  have hew₀ : e w₀ = ⟨0, hm⟩ := by simp [e]
  let eqB : QBasis n W ≃ QBasis n (Fin m) :=
    (Equiv.refl (Option (Fin n))).prodCongr
      ((Equiv.refl Bool).prodCongr (e.prodCongr (Equiv.refl Bool)))
  let Φ : QState n W ≃ₗᵢ[ℂ] QState n (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eqB
  let U' : ℕ → QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m) :=
    fun t ↦ (Φ.symm.trans (U t)).trans Φ
  have hΦ_ket (p : QBasis n W) : Φ (Cslib.Quantum.ket p) = Cslib.Quantum.ket (eqB p) := by
    ext q
    simp [Φ, Cslib.Quantum.ket_apply, Equiv.symm_apply_eq]
  have hΦ_oracle (x : BitString n) (ψ : QState n W) :
      bitOracle x (Φ ψ) = Φ (bitOracle x ψ) := by
    ext ⟨q, b, j, out⟩
    cases q with
    | none => rfl
    | some i => rfl
  have hrun (x : BitString n) (t : ℕ) :
      runQuantum U' (Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false)) x t =
        Φ (runQuantum U (Cslib.Quantum.ket (none, false, w₀, false)) x t) := by
    induction t with
    | zero =>
      have hk : Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false) =
          Φ (Cslib.Quantum.ket (none, false, w₀, false)) := by
        rw [hΦ_ket]; simp [eqB, hew₀]
      simp [runQuantum, U', hk]
    | succ t ih =>
      simp only [runQuantum, U', LinearIsometryEquiv.trans_apply, ih, hΦ_oracle,
        LinearIsometryEquiv.symm_apply_apply]
  have hprob (ψ : QState n W) : acceptProb (Φ ψ) = acceptProb ψ := by
    simp only [acceptProb, Cslib.Quantum.measureProb]
    refine Finset.sum_bij (fun p _ ↦ eqB.symm p) ?_ ?_ ?_ ?_
    · intro ⟨q, b, j, out⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact eqB.symm.injective h
    · intro ⟨q, b, w, out⟩ hp
      refine ⟨eqB (q, b, w, out), ?_, eqB.symm_apply_apply _⟩
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _
      rfl
  refine ⟨m, hm, U', fun x ↦ ?_⟩
  rw [hrun x T, hprob]
  exact hU x

/-- Householder unitary: for any two unit vectors `e, ψ` in a finite-dimensional complex
Euclidean space `EuclideanSpace ℂ ι`, there is a unitary mapping `e` to `ψ`. -/
private theorem exists_unitary_apply_eq {ι : Type*} [Fintype ι]
    (e ψ : EuclideanSpace ℂ ι) (he : ‖e‖ = 1) (hψ : ‖ψ‖ = 1) :
    ∃ V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι, V e = ψ := by
  let c : ℂ := inner ℂ e ψ
  let α : ℂ := if c = 0 then 1 else -(starRingEnd ℂ c / (‖c‖ : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    by_cases hc : c = 0
    · simp [α, hc]
    · have hcpos : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      simp only [α, hc, ↓reduceIte, norm_neg, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c), div_self hcpos]
  have hα_mul : α * c = -((‖c‖ : ℝ) : ℂ) := by
    by_cases hc : c = 0
    · simp [α, hc]
    · have hcpos : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      simp only [α, hc, ↓reduceIte, neg_mul, div_mul_eq_mul_div]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
        mul_div_cancel_right₀ _ hcpos]
  have hα_inner : inner ℂ e (α • ψ) = -((‖c‖ : ℝ) : ℂ) := by
    rw [inner_smul_right, ← hα_mul]
  let u : EuclideanSpace ℂ ι := e - α • ψ
  have hu_norm_sq : ‖u‖ ^ 2 = 2 * (1 + ‖c‖) := by
    have h1 := @norm_sub_sq ℂ (EuclideanSpace ℂ ι) _ _ _ e (α • ψ)
    rw [norm_smul, hα_norm, he, hψ, one_mul, one_pow, hα_inner, RCLike.re_to_complex,
      Complex.neg_re, Complex.ofReal_re] at h1
    linarith
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    rw [hu_norm_sq]
    have : 0 ≤ ‖c‖ := norm_nonneg c
    linarith
  -- Reflection `R v = v - (2 / ‖u‖²) • ⟨u, v⟩ • u`.
  let Rlin : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun v ↦ v - ((2 / ((‖u‖ ^ 2 : ℝ) : ℂ)) * inner ℂ u v) • u
      map_add' := fun v w ↦ by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun s v ↦ by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        congr 2
        ring }
  have hR_norm (v : EuclideanSpace ℂ ι) : ‖Rlin v‖ = ‖v‖ := by
    have hsq : ‖Rlin v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [@norm_sub_sq ℂ (EuclideanSpace ℂ ι) _ _ _ v _]
      set k : ℂ := (2 / ((‖u‖ ^ 2 : ℝ) : ℂ)) * inner ℂ u v
      have h1 : ‖k • u‖ ^ 2 = 4 * ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2 := by
        rw [norm_smul, mul_pow, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hu_pos]
        field_simp [hu_pos.ne']
        ring
      have h2 : RCLike.re (inner ℂ v (k • u)) = 2 * ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2 := by
        rw [RCLike.re_to_complex, inner_smul_right]
        have hsym : inner ℂ v u = starRingEnd ℂ (inner ℂ u v) := (inner_conj_symm v u).symm
        rw [hsym]
        have hmul : k * starRingEnd ℂ (inner ℂ u v) =
            ((2 * ‖inner ℂ u v‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : ℂ) := by
          simp only [k, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; ring
        rw [hmul, Complex.ofReal_re]
      rw [h1, h2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let R : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := Rlin, norm_map' := hR_norm }
  have hRe : R e = α • ψ := by
    have hue : inner ℂ u e = (((1 + ‖c‖ : ℝ) : ℂ)) := by
      simp only [u, inner_sub_left, inner_self_eq_norm_sq_to_K, he]
      have hconj : inner ℂ (α • ψ) e = starRingEnd ℂ (inner ℂ e (α • ψ)) :=
        (inner_conj_symm (α • ψ) e).symm
      rw [hconj, hα_inner, map_neg, Complex.conj_ofReal]
      push_cast; ring
    have hcoeff : (2 / ((‖u‖ ^ 2 : ℝ) : ℂ)) * inner ℂ u e = 1 := by
      rw [hue, hu_norm_sq]
      push_cast
      have hne : (1 + (‖c‖ : ℂ)) ≠ 0 := by
        exact_mod_cast (by linarith [norm_nonneg c] : (1 : ℝ) + ‖c‖ ≠ 0)
      field_simp [hne]
    change e - ((2 / ((‖u‖ ^ 2 : ℝ) : ℂ)) * inner ℂ u e) • u = α • ψ
    rw [hcoeff, one_smul]
    simp [u]
  -- Scale by `α⁻¹` to obtain a linear isometry sending `e ↦ ψ`, then upgrade to unitary equiv.
  let αinv : ℂ := α⁻¹
  have hαinv_norm : ‖αinv‖ = 1 := by simp [αinv, hα_norm]
  let S : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    { toLinearMap := αinv • R.toLinearMap
      norm_map' := fun v ↦ by
        simp only [LinearMap.smul_apply, norm_smul, hαinv_norm, one_mul,
          LinearIsometry.coe_toLinearMap, R.norm_map] }
  have hS_surj : Function.Surjective S :=
    LinearMap.injective_iff_surjective.mp S.injective
  let V : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    LinearIsometryEquiv.ofSurjective S hS_surj
  refine ⟨V, ?_⟩
  change αinv • R e = ψ
  have hαne : α ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; exact one_ne_zero)
  rw [hRe, smul_smul, inv_mul_cancel₀ hαne, one_smul]

end UnitaryHelpers

/-! ### Reversible simulation of deterministic and randomized trees (`fact:q-r-d-relations`) -/

section ClassicalSimulation

/-- Follow a decision tree `t` for `s` steps using recorded query answers `a : Fin d → Bool`. -/
private def followTree {n d : ℕ} (t : DecisionTree (Fin n) Bool) (a : Fin d → Bool) :
    ℕ → DecisionTree (Fin n) Bool
  | 0 => t
  | s + 1 =>
    match followTree t a s with
    | .leaf b => .leaf b
    | .node _ t₀ t₁ =>
      if h : s < d then cond (a ⟨s, h⟩) t₁ t₀ else .leaf false

/-- `followTree t a s` depends only on the first `s` entries of `a`. -/
private theorem followTree_congr {n d : ℕ} (t : DecisionTree (Fin n) Bool)
    {a a' : Fin d → Bool} {s : ℕ} (h : ∀ j : Fin d, j.val < s → a j = a' j) :
    followTree t a s = followTree t a' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [followTree]
    rw [ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]
    cases followTree t a' s with
    | leaf b => rfl
    | node i t₀ t₁ =>
      split_ifs with hs
      · rw [h ⟨s, hs⟩ (Nat.lt_succ_self s)]
      · rfl

/-- Depth decreases by at least 1 along each step of `followTree` until reaching a leaf. -/
private theorem depth_followTree_le {n d : ℕ} (t : DecisionTree (Fin n) Bool)
    (a : Fin d → Bool) (s : ℕ) :
    (followTree t a s).depth ≤ t.depth - s ∧
      (t.depth ≤ s → ∃ b, followTree t a s = .leaf b) := by
  have hbound : ∀ k, (followTree t a k).depth ≤ t.depth - k := by
    intro k
    induction k with
    | zero => simp [followTree]
    | succ k ihk =>
      simp only [followTree]
      cases hfk : followTree t a k with
      | leaf b => simp
      | node j u₀ u₁ =>
        rw [hfk, DecisionTree.depth_node] at ihk
        split_ifs with hk
        · cases a ⟨k, hk⟩ <;> simp <;> omega
        · simp
  refine ⟨hbound s, fun hd ↦ ?_⟩
  have h0 : (followTree t a s).depth = 0 := by
    have := hbound s; omega
  cases hcur : followTree t a s with
  | leaf b => exact ⟨b, rfl⟩
  | node _ _ _ =>
    rw [hcur, DecisionTree.depth_node] at h0
    omega

/-- The leaf output of a tree (defaulting to `false` on internal nodes). -/
private def treeLeafVal {n : ℕ} : DecisionTree (Fin n) Bool → Bool
  | .leaf b => b
  | .node _ _ _ => false

/-- At step `s`, the basis involution preparing the `s`-th query of tree `t`. -/
private def prepPerm {n d : ℕ} (t : DecisionTree (Fin n) Bool) (s : ℕ) :
    Equiv.Perm (QBasis n (Fin d → Bool)) where
  toFun
    | (q, b, a, out) =>
      match followTree t a s with
      | .leaf _ => (q, b, a, out)
      | .node i _ _ =>
        if q = none then (some i, b, a, out)
        else if q = some i then (none, b, a, out)
        else (q, b, a, out)
  invFun
    | (q, b, a, out) =>
      match followTree t a s with
      | .leaf _ => (q, b, a, out)
      | .node i _ _ =>
        if q = none then (some i, b, a, out)
        else if q = some i then (none, b, a, out)
        else (q, b, a, out)
  left_inv
    | (q, b, a, out) => by
      dsimp only
      cases hcur : followTree t a s with
      | leaf _ => simp [hcur]
      | node i _ _ =>
        by_cases h1 : q = none
        · subst h1; simp [hcur]
        · by_cases h2 : q = some i
          · subst h2; simp [hcur]
          · simp [hcur, h1, h2]
  right_inv
    | (q, b, a, out) => by
      dsimp only
      cases hcur : followTree t a s with
      | leaf _ => simp [hcur]
      | node i _ _ =>
        by_cases h1 : q = none
        · subst h1; simp [hcur]
        · by_cases h2 : q = some i
          · subst h2; simp [hcur]
          · simp [hcur, h1, h2]

/-- Basis involution swapping the target bit `b` with workspace answer slot `a s`. -/
private def storePerm {n d : ℕ} (s : Fin d) : Equiv.Perm (QBasis n (Fin d → Bool)) where
  toFun
    | (q, b, a, out) => (q, a s, Function.update a s b, out)
  invFun
    | (q, b, a, out) => (q, a s, Function.update a s b, out)
  left_inv
    | (q, b, a, out) => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
  right_inv
    | (q, b, a, out) => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

/-- Final basis involution XORing the leaf value of `followTree t a d` into the output qubit. -/
private def finalPerm {n d : ℕ} (t : DecisionTree (Fin n) Bool) :
    Equiv.Perm (QBasis n (Fin d → Bool)) where
  toFun
    | (q, b, a, out) => (q, b, a, out ^^ treeLeafVal (followTree t a d))
  invFun
    | (q, b, a, out) => (q, b, a, out ^^ treeLeafVal (followTree t a d))
  left_inv
    | (q, b, a, out) => by simp
  right_inv
    | (q, b, a, out) => by simp

/-- Step-`s` unitary permutation for reversible simulation of a decision tree `t` of depth `≤ d`. -/
private def treeStepPerm {n d : ℕ} (t : DecisionTree (Fin n) Bool) (s : ℕ) :
    Equiv.Perm (QBasis n (Fin d → Bool)) :=
  if h0 : s = 0 then
    if d = 0 then finalPerm t else prepPerm t 0
  else if hs : s < d then
    prepPerm t s * prepPerm t (s - 1) * storePerm ⟨s - 1, by omega⟩
  else if hsd : s = d then
    finalPerm t * prepPerm t (d - 1) * storePerm ⟨d - 1, by omega⟩
  else 1

/-- The recorded answers after `s` steps of running tree `t` on input `x`. -/
private def treeHistory {n d : ℕ} (t : DecisionTree (Fin n) Bool) (x : BitString n) :
    ℕ → (Fin d → Bool)
  | 0 => fun _ ↦ false
  | s + 1 =>
    let a := treeHistory t x s
    match followTree t a s with
    | .leaf _ => a
    | .node i _ _ =>
      if h : s < d then Function.update a ⟨s, h⟩ (x i) else a

/-- Entries at indices `≥ s` in `treeHistory t x s` remain `false`. -/
private theorem treeHistory_eq_false_of_le {n d : ℕ} (t : DecisionTree (Fin n) Bool)
    (x : BitString n) (s : ℕ) (j : Fin d) (hj : s ≤ j.val) :
    treeHistory t x s j = false := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [treeHistory]
    cases followTree t (treeHistory t x s) s with
    | leaf _ => exact ih (by omega)
    | node i _ _ =>
      by_cases hs : s < d
      · simp only [hs, ↓reduceDIte]
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        exact ih (by omega)
      · simp only [hs, ↓reduceDIte]
        exact ih (by omega)

/-- `followTree t (treeHistory t x s) s` always evaluates to `t.eval x`. -/
private theorem eval_followTree_treeHistory {n : ℕ} (d : ℕ) (t : DecisionTree (Fin n) Bool)
    (x : BitString n) {s : ℕ} (hs : s ≤ d) :
    (followTree t (treeHistory (d := d) t x s) s).eval x = t.eval x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' : s < d := by omega
    have hcongr : followTree t (treeHistory (d := d) t x (s + 1)) s =
        followTree t (treeHistory (d := d) t x s) s := by
      refine followTree_congr t fun j hj ↦ ?_
      simp only [treeHistory]
      cases followTree t (treeHistory (d := d) t x s) s with
      | leaf _ => rfl
      | node i _ _ =>
        simp only [hs', ↓reduceDIte]
        rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    have hstep : followTree t (treeHistory (d := d) t x (s + 1)) (s + 1) =
        match followTree t (treeHistory (d := d) t x s) s with
        | .leaf b => .leaf b
        | .node i t₀ t₁ => cond (x i) t₁ t₀ := by
      simp only [followTree, hcongr]
      cases hcur : followTree t (treeHistory (d := d) t x s) s with
      | leaf b => rfl
      | node i t₀ t₁ =>
        simp only [hs', ↓reduceDIte, treeHistory, hcur, Function.update_self]
    rw [hstep]
    have hprev := ih (by omega)
    cases hcur : followTree t (treeHistory (d := d) t x s) s with
    | leaf b => simpa [hcur] using hprev
    | node i t₀ t₁ =>
      rw [hcur] at hprev
      cases hx : x i <;> simpa [hx] using hprev

/-- One reversible simulation step advances `treeHistory` from `s` to `s + 1`. -/
private theorem reversible_step {n d : ℕ} (t : DecisionTree (Fin n) Bool) (x : BitString n)
    {s : ℕ} (hs : s < d) :
    prepPerm (d := d) t s (storePerm ⟨s, hs⟩ (bitOraclePerm x
        (prepPerm t s (none, false, treeHistory t x s, false)))) =
      (none, false, treeHistory t x (s + 1), false) := by
  have hzero : treeHistory t x s ⟨s, hs⟩ = false :=
    treeHistory_eq_false_of_le t x s ⟨s, hs⟩ le_rfl
  simp only [prepPerm, Equiv.coe_fn_mk, treeHistory]
  cases hcur : followTree t (treeHistory t x s) s with
  | leaf b =>
    have hupd : Function.update (treeHistory t x s) ⟨s, hs⟩ false = treeHistory t x s :=
      Function.update_eq_self_iff.mpr hzero.symm
    simp [bitOraclePerm, storePerm, hzero, hupd, hcur]
  | node i t₀ t₁ =>
    have hcongr : followTree t (Function.update (treeHistory t x s) ⟨s, hs⟩ (x i)) s =
        .node i t₀ t₁ := by
      rw [← hcur]
      refine followTree_congr t fun j hj ↦ ?_
      rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    simp [bitOraclePerm, storePerm, hzero, hcongr, hs]

/-- Running the `d`-query reversible simulator of a decision tree `t` of depth `≤ d` on `|0⟩`
produces the exact computational basis ket `|none, false, history, t.eval x⟩`. -/
private theorem runQuantum_treeStepPerm {n d : ℕ} (t : DecisionTree (Fin n) Bool)
    (ht : t.depth ≤ d) (x : BitString n) :
    runQuantum (fun s ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm t s))
        (Cslib.Quantum.ket (none, false, (fun _ : Fin d ↦ false), false)) x d =
      Cslib.Quantum.ket (none, false, treeHistory t x d, t.eval x) := by
  have hperm_ket (e : Equiv.Perm (QBasis n (Fin d → Bool))) (p : QBasis n (Fin d → Bool)) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (Cslib.Quantum.ket p) =
        Cslib.Quantum.ket (e p) := by
    ext q
    simp [Cslib.Quantum.ket_apply, Equiv.symm_apply_eq]
  have hleaf : treeLeafVal (followTree t (treeHistory (d := d) t x d) d) = t.eval x := by
    obtain ⟨b, hb⟩ := (depth_followTree_le t (treeHistory (d := d) t x d) d).2 ht
    have hev := eval_followTree_treeHistory d t x le_rfl
    rw [hb, DecisionTree.eval_leaf] at hev
    rw [hb, treeLeafVal, hev]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [runQuantum, treeStepPerm, ↓reduceDIte, ↓reduceIte, hperm_ket]
    simp only [treeHistory] at hleaf
    simp [finalPerm, hleaf, treeHistory]
  · -- Maintain `runQuantum ... s = ket (prepPerm t s (none, false, treeHistory t x s, false))`
    -- for all `s < d`.
    have hinv (s : ℕ) (hs : s < d) :
        runQuantum (fun r ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm t r))
            (Cslib.Quantum.ket (none, false, (fun _ : Fin d ↦ false), false)) x s =
          Cslib.Quantum.ket (prepPerm t s (none, false, treeHistory t x s, false)) := by
      induction s with
      | zero =>
        have hne : d ≠ 0 := by omega
        simp only [runQuantum, treeStepPerm, ↓reduceDIte, hne, ↓reduceIte, hperm_ket]
        rfl
      | succ s ih =>
        have hs' : s < d := by omega
        simp only [runQuantum, ih hs', bitOracle, hperm_ket]
        have hstep_perm : treeStepPerm t (s + 1) =
            prepPerm t (s + 1) * prepPerm t s * storePerm ⟨s, hs'⟩ := by
          simp [treeStepPerm, hs]
        rw [hstep_perm]
        congr 1
        have hrev := reversible_step (d := d) t x hs'
        change prepPerm t (s + 1) (prepPerm t s (storePerm ⟨s, hs'⟩ (bitOraclePerm x
          (prepPerm t s (none, false, treeHistory t x s, false))))) = _
        rw [hrev]
    -- Final step `d = (d - 1) + 1`.
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm : m < m + 1 := Nat.lt_succ_self m
    simp only [runQuantum, hinv m hm, bitOracle, hperm_ket]
    have hstep_final : treeStepPerm t (m + 1) =
        finalPerm t * prepPerm t m * storePerm ⟨m, hm⟩ := by
      simp [treeStepPerm]
    rw [hstep_final]
    congr 1
    have hrev := reversible_step (d := m + 1) t x hm
    change finalPerm t (prepPerm t m (storePerm ⟨m, hm⟩ (bitOraclePerm x
      (prepPerm t m (none, false, treeHistory t x m, false))))) = _
    rw [hrev]
    simp [finalPerm, hleaf]

/-- **Exact quantum query complexity is at most deterministic decision tree complexity**:
`Q_E(f) ≤ D(f)` (part of `fact:q-r-d-relations`). -/
theorem exactQuantumComplexity_le_complexity {n : ℕ} (f : BooleanFunction n) :
    exactQuantumComplexity f ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, htd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  refine Nat.sInf_le ?_
  refine quantumComputes_of_equiv (W := Fin (DecisionTree.complexity f) → Bool)
    (fun _ ↦ false)
    (fun s ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm t s)) fun x ↦ ?_
  rw [runQuantum_treeStepPerm t htd.le x]
  simp only [acceptProb, Cslib.Quantum.measureProb, Cslib.Quantum.ket_apply]
  have hprob :
      (∑ p ∈ univ.filter fun p : QBasis n (Fin (DecisionTree.complexity f) → Bool) ↦
          p.2.2.2 = true,
        ‖if p = (none, false, treeHistory t x (DecisionTree.complexity f), t.eval x)
          then (1 : ℂ) else 0‖ ^ 2) = bitVal ℝ (f x) := by
    rw [ht x]
    cases hfx : f x with
    | false =>
      rw [bitVal_false]
      refine sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.2.2.2 = true := (mem_filter.mp hp).2
      have hne : p ≠ (none, false, treeHistory t x (DecisionTree.complexity f), false) :=
        fun h ↦ by subst h; simp at hp1
      simp [hne]
    | true =>
      rw [bitVal_true]
      rw [sum_eq_single (none, false, treeHistory t x (DecisionTree.complexity f), true)]
      · simp
      · intro p _ hne; simp [hne]
      · simp
  rw [hprob, sub_self, abs_zero]
  rfl

/-- **Bounded-error quantum query complexity is at most randomized query complexity**:
`Q_ε(f) ≤ R_ε(f)` for every `ε ≥ 0` (part of `fact:q-r-d-relations`). -/
theorem quantumQueryComplexity_le_randomizedComplexity {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    quantumQueryComplexity ε f ≤ randomizedComplexity ε f := by
  classical
  obtain ⟨μ, hμ, hμd⟩ := exists_computes_depth_eq_randomizedComplexity (ε := ε) f
  set d := randomizedComplexity ε f
  let G := { t : DecisionTree (Fin n) Bool // t ∈ μ.weights.support }
  have hGne : Nonempty G := by
    obtain ⟨t, ht⟩ := μ.support_weights_nonempty
    exact ⟨⟨t, ht⟩⟩
  obtain ⟨g₀⟩ := hGne
  let W := G × (Fin d → Bool)
  -- Superposition over trees drawn from `μ`: `∑ g, √(μ g) • |none, false, (g, 0), false⟩`.
  let ψ_sup : QState n W :=
    ∑ g : G, ((√(μ.weights g.1) : ℝ) : ℂ) •
      Cslib.Quantum.ket (none, false, (g, fun _ ↦ false), false)
  have hψ_sup_norm : ‖ψ_sup‖ = 1 := by
    have hsq : ‖ψ_sup‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (p : QBasis n W) :
          ψ_sup.ofLp p =
            if p.1 = none ∧ p.2.1 = false ∧ p.2.2.1.2 = (fun _ ↦ false) ∧ p.2.2.2 = false then
              ((√(μ.weights p.2.2.1.1.1) : ℝ) : ℂ)
            else 0 := by
        rcases p with ⟨q, b, ⟨g, a⟩, out⟩
        simp only [ψ_sup, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Cslib.Quantum.ket_apply]
        by_cases hc : q = none ∧ b = false ∧ a = (fun _ ↦ false) ∧ out = false
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
          simp only [and_self, ↓reduceIte]
          rw [sum_eq_single g]
          · simp
          · intro g' _ hne
            have : ¬(((none : Option (Fin n)), false, (g, fun _ : Fin d ↦ false), false) =
                ((none : Option (Fin n)), false, (g', fun _ : Fin d ↦ false), false)) := fun h ↦
              hne (by cases h; rfl)
            simp [this]
          · simp
        · simp only [hc, ↓reduceIte]
          refine sum_eq_zero fun g' _ ↦ ?_
          have : ¬((q, b, (g, a), out) =
              ((none : Option (Fin n)), false, (g', fun _ : Fin d ↦ false), false)) := fun h ↦ by
            cases h; exact hc ⟨rfl, rfl, rfl, rfl⟩
          simp [this]
      simp_rw [hcoord]
      have htot : ∑ g : G, μ.weights g.1 = 1 := by
        have := μ.total
        rw [Finsupp.sum] at this
        exact (Finset.sum_attach μ.weights.support _).trans this
      calc
        ∑ p : QBasis n W,
            ‖if p.1 = none ∧ p.2.1 = false ∧ p.2.2.1.2 = (fun _ ↦ false) ∧ p.2.2.2 = false then
              ((√(μ.weights p.2.2.1.1.1) : ℝ) : ℂ) else 0‖ ^ 2
          = ∑ p ∈ univ.filter (fun p : QBasis n W ↦
                p.1 = none ∧ p.2.1 = false ∧ p.2.2.1.2 = (fun _ ↦ false) ∧ p.2.2.2 = false),
              ‖((√(μ.weights p.2.2.1.1.1) : ℝ) : ℂ)‖ ^ 2 := by
            rw [sum_filter]
            refine sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        _ = ∑ g : G, ‖((√(μ.weights g.1) : ℝ) : ℂ)‖ ^ 2 := by
            refine sum_bij'
              (fun p _ ↦ p.2.2.1.1)
              (fun g _ ↦ (none, false, (g, fun _ ↦ false), false))
              (fun _ _ ↦ mem_univ _)
              (fun _ _ ↦ by simp)
              (fun ⟨q, b, ⟨g, a⟩, out⟩ hp ↦ by
                obtain ⟨rfl, rfl, rfl, rfl⟩ := (mem_filter.mp hp).2
                rfl)
              (fun _ _ ↦ rfl)
              (fun _ _ ↦ rfl)
        _ = ∑ g : G, μ.weights g.1 := by
            refine sum_congr rfl fun g _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sq_sqrt (μ.weights_nonneg g.1)]
        _ = 1 := htot
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  -- Prepare `ψ_sup` from `|0⟩` via Householder unitary `V₀`.
  have hket_norm : ‖(Cslib.Quantum.ket (none, false, (g₀, fun _ : Fin d ↦ false), false) :
      QState n W)‖ = 1 := by
    have hsq : ‖(Cslib.Quantum.ket (none, false, (g₀, fun _ : Fin d ↦ false), false) :
        QState n W)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [sum_eq_single (none, false, (g₀, fun _ : Fin d ↦ false), false)]
      · simp [Cslib.Quantum.ket_apply]
      · intro p _ hne; simp [Cslib.Quantum.ket_apply, hne]
      · simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  obtain ⟨V₀, hV₀⟩ := exists_unitary_apply_eq
    (Cslib.Quantum.ket (none, false, (g₀, fun _ : Fin d ↦ false), false)) ψ_sup
    hket_norm hψ_sup_norm
  -- Controlled step permutation applying `treeStepPerm g.1 s` to each slice `g : G`.
  let ctrlStep (s : ℕ) : Equiv.Perm (QBasis n W) :=
    { toFun := fun (q, b, (g, a), out) ↦
        let p := treeStepPerm g.1 s (q, b, a, out)
        (p.1, p.2.1, (g, p.2.2.1), p.2.2.2)
      invFun := fun (q, b, (g, a), out) ↦
        let p := (treeStepPerm g.1 s).symm (q, b, a, out)
        (p.1, p.2.1, (g, p.2.2.1), p.2.2.2)
      left_inv := fun ⟨q, b, ⟨g, a⟩, out⟩ ↦ by simp
      right_inv := fun ⟨q, b, ⟨g, a⟩, out⟩ ↦ by simp }
  let U : ℕ → QState n W ≃ₗᵢ[ℂ] QState n W := fun s ↦
    if s = 0 then V₀.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep 0))
    else LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep s)
  -- Embed a slice state into the controlled workspace at index `g`.
  let embed (g : G) (φ : QState n (Fin d → Bool)) : QState n W :=
    WithLp.toLp 2 fun (q, b, (g', a), out) ↦ if g' = g then φ.ofLp (q, b, a, out) else 0
  have hembed_ket (g : G) (p : QBasis n (Fin d → Bool)) :
      embed g (Cslib.Quantum.ket p) =
        Cslib.Quantum.ket (p.1, p.2.1, (g, p.2.2.1), p.2.2.2) := by
    ext ⟨q, b, ⟨g', a⟩, out⟩
    simp only [embed, Cslib.Quantum.ket_apply]
    rcases p with ⟨q₀, b₀, a₀, out₀⟩
    by_cases hg : g' = g
    · subst hg
      have hpair : ((g', a) = (g', a₀)) ↔ a = a₀ := by simp
      simp [hpair]
    · have hne : (q, b, (g', a), out) ≠ (q₀, b₀, (g, a₀), out₀) := fun h ↦ by
        cases h; exact hg rfl
      simp [hg, hne]
  have hembed_oracle (g : G) (x : BitString n) (φ : QState n (Fin d → Bool)) :
      bitOracle x (embed g φ) = embed g (bitOracle x φ) := by
    ext ⟨q, b, ⟨g', a⟩, out⟩
    cases q <;> by_cases hg : g' = g <;> simp [bitOracle, bitOraclePerm, embed, hg]
  have hembed_step (g : G) (s : ℕ) (φ : QState n (Fin d → Bool)) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ctrlStep s) (embed g φ) =
        embed g (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm g.1 s) φ) := by
    ext ⟨q, b, ⟨g', a⟩, out⟩
    by_cases hg : g' = g
    · subst hg; simp [embed, ctrlStep]
    · simp [embed, ctrlStep, hg]
  have hrun (x : BitString n) (s : ℕ) :
      runQuantum U (Cslib.Quantum.ket (none, false, (g₀, fun _ ↦ false), false)) x s =
        ∑ g : G, ((√(μ.weights g.1) : ℝ) : ℂ) •
          embed g (runQuantum (fun r ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm g.1 r))
            (Cslib.Quantum.ket (none, false, (fun _ : Fin d ↦ false), false)) x s) := by
    induction s with
    | zero =>
      simp only [runQuantum, U, ↓reduceIte, LinearIsometryEquiv.trans_apply, hV₀]
      simp only [ψ_sup, map_sum, map_smul]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [← hembed_ket g (none, false, fun _ ↦ false, false), hembed_step]
    | succ s ih =>
      simp only [runQuantum, U, Nat.succ_ne_zero, ↓reduceIte, ih, map_sum, map_smul]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [hembed_oracle, hembed_step]
  refine Nat.sInf_le ?_
  refine quantumComputes_of_equiv (W := W) (g₀, fun _ ↦ false) U fun x ↦ ?_
  have hrun_congr : ∀ ψ₁ : QState n W,
      ψ₁ = Cslib.Quantum.ket (none, false, (g₀, fun _ : Fin d ↦ false), false) →
      runQuantum U ψ₁ x d =
        runQuantum U (Cslib.Quantum.ket (none, false, (g₀, fun _ : Fin d ↦ false), false)) x d :=
    fun _ h ↦ h ▸ rfl
  rw [hrun_congr _ (by ext p; simp [Cslib.Quantum.ket_apply]), hrun x d]
  have hfinal :
      (∑ g : G, ((√(μ.weights g.1) : ℝ) : ℂ) •
        embed g (runQuantum (fun r ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm g.1 r))
          (Cslib.Quantum.ket (none, false, (fun _ : Fin d ↦ false), false)) x d)) =
      ∑ g : G, ((√(μ.weights g.1) : ℝ) : ℂ) •
        Cslib.Quantum.ket (none, false, (g, treeHistory g.1 x d), g.1.eval x) := by
    refine sum_congr rfl fun g _ ↦ ?_
    have hgd : g.1.depth ≤ d := hμd ▸ RandomizedDecisionTree.depth_le_depth g.2
    rw [runQuantum_treeStepPerm g.1 hgd x, hembed_ket]
  rw [hfinal]
  -- Compute acceptance probability as `∑_{g : g.eval x = true} μ(g)`.
  let ψ_fin : QState n W :=
    ∑ g : G, ((√(μ.weights g.1) : ℝ) : ℂ) •
      Cslib.Quantum.ket ((none : Option (Fin n)), false, (g, treeHistory (d := d) g.1 x d),
        g.1.eval x)
  have hprob :
      acceptProb ψ_fin =
      ∑ g ∈ univ.filter (fun g : G ↦ g.1.eval x = true), μ.weights g.1 := by
    simp only [acceptProb, Cslib.Quantum.measureProb]
    have hterm (p : QBasis n W) :
        ψ_fin.ofLp p =
        if p = (none, false, (p.2.2.1.1, treeHistory p.2.2.1.1.1 x d), p.2.2.1.1.1.eval x) then
          ((√(μ.weights p.2.2.1.1.1) : ℝ) : ℂ)
        else 0 := by
      simp only [ψ_fin, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Cslib.Quantum.ket_apply]
      rw [sum_eq_single p.2.2.1.1]
      · split_ifs <;> simp
      · intro g _ hne
        have : p ≠ (none, false, (g, treeHistory g.1 x d), g.1.eval x) := fun h ↦ by
          rw [h] at hne; exact hne rfl
        simp [this]
      · simp
    simp_rw [hterm]
    trans (∑ p ∈ (univ.filter fun p : QBasis n W ↦ p.2.2.2 = true).filter
        (fun p ↦ p = (none, false, (p.2.2.1.1, treeHistory p.2.2.1.1.1 x d), p.2.2.1.1.1.eval x)),
        ‖((√(μ.weights p.2.2.1.1.1) : ℝ) : ℂ)‖ ^ 2)
    · conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun p _ ↦ by split_ifs <;> simp
    · refine sum_bij (fun p _ ↦ p.2.2.1.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (mem_filter.mp (mem_filter.mp hp).1).2
        have hp2 := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hp2] at hp1
        exact hp1
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (mem_filter.mp hp₁).2
        have h2 := (mem_filter.mp hp₂).2
        rw [h1, h2, heq]
      · intro g hg
        have hge : g.1.eval x = true := (mem_filter.mp hg).2
        refine ⟨(none, false, (g, treeHistory g.1 x d), true), ?_, rfl⟩
        simp [hge]
      · intro p _
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (μ.weights_nonneg _)]
  -- Compare `|∑_{g : g.eval x = true} μ(g) - bitVal ℝ (f x)|` with `μ.errorProb f x`.
  have htot : ∑ g : G, μ.weights g.1 = 1 := by
    have := μ.total; rw [Finsupp.sum] at this
    exact (Finset.sum_attach μ.weights.support _).trans this
  have herr_eq : |acceptProb ψ_fin - bitVal ℝ (f x)| = μ.errorProb f x := by
    rw [hprob, RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum]
    have hsumG :
        ∑ t ∈ μ.weights.support, μ.weights t * (if t.eval x = f x then (0 : ℝ) else 1) =
          ∑ g : G, μ.weights g.1 * (if g.1.eval x = f x then (0 : ℝ) else 1) := by
      simpa [G] using (Finset.sum_attach μ.weights.support _).symm
    rw [hsumG]
    cases hfx : f x with
    | false =>
      rw [bitVal_false, sub_zero, abs_of_nonneg (sum_nonneg fun g _ ↦ μ.weights_nonneg g.1)]
      rw [sum_filter]
      refine sum_congr rfl fun g _ ↦ by cases g.1.eval x <;> simp
    | true =>
      conv_lhs => rw [bitVal_true, ← htot]
      have hdiff :
          (∑ g ∈ univ.filter (fun g : G ↦ g.1.eval x = true), μ.weights g.1) -
            ∑ g : G, μ.weights g.1 =
          -(∑ g : G, μ.weights g.1 * (if g.1.eval x = true then (0 : ℝ) else 1)) := by
        rw [sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun g _ ↦ by cases g.1.eval x <;> simp
      rw [hdiff, abs_neg, abs_of_nonneg (sum_nonneg fun g _ ↦
        mul_nonneg (μ.weights_nonneg g.1) (by split_ifs <;> norm_num))]
  rw [herr_eq]
  exact hμ x

/-- Every Boolean function admits a quantum query algorithm computing it with error `ε` in
`D(f)` queries (by simulating an optimal deterministic decision tree). -/
private theorem exists_quantumComputes {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    ∃ T, QuantumComputes f ε T := by
  obtain ⟨t, ht, htd⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  refine ⟨DecisionTree.complexity f,
    quantumComputes_of_equiv (W := Fin (DecisionTree.complexity f) → Bool)
      (fun _ ↦ false)
      (fun s ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (treeStepPerm t s)) fun x ↦ ?_⟩
  rw [runQuantum_treeStepPerm t htd.le x]
  simp only [acceptProb, Cslib.Quantum.measureProb, Cslib.Quantum.ket_apply]
  have hp :
      (∑ p ∈ univ.filter fun p : QBasis n (Fin (DecisionTree.complexity f) → Bool) ↦
          p.2.2.2 = true,
        ‖if p = (none, false, treeHistory t x (DecisionTree.complexity f), t.eval x)
          then (1 : ℂ) else 0‖ ^ 2) = bitVal ℝ (f x) := by
    rw [ht x]
    cases hfx : f x with
    | false =>
      rw [bitVal_false]
      refine sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.2.2.2 = true := (mem_filter.mp hp).2
      have hne : p ≠ (none, false, treeHistory t x (DecisionTree.complexity f), false) :=
        fun h ↦ by subst h; simp at hp1
      simp [hne]
    | true =>
      rw [bitVal_true, sum_eq_single
        (none, false, treeHistory t x (DecisionTree.complexity f), true)]
      · simp
      · intro p _ hne; simp [hne]
      · simp
  rw [hp, sub_self, abs_zero]
  exact NNReal.coe_nonneg ε

/-- `Q_ε(f)` is antitone in `ε`. -/
theorem quantumQueryComplexity_antitone {n : ℕ} {ε δ : ℝ≥0} (hεδ : ε ≤ δ)
    (f : BooleanFunction n) :
    quantumQueryComplexity δ f ≤ quantumQueryComplexity ε f := by
  obtain ⟨m', hm', U', hU'⟩ :=
    Nat.sInf_mem (s := { T : ℕ | QuantumComputes f ε T }) (exists_quantumComputes ε f)
  exact Nat.sInf_le ⟨m', hm', U', fun x ↦ (hU' x).trans (by exact_mod_cast hεδ)⟩

/-- `Q(f) ≤ Q_E(f)`. -/
theorem boundedErrorQuantumComplexity_le_exactQuantumComplexity {n : ℕ} (f : BooleanFunction n) :
    boundedErrorQuantumComplexity f ≤ exactQuantumComplexity f :=
  quantumQueryComplexity_antitone (by positivity) f

/-- **Fact `fact:q-r-d-relations`**:
`Q(f) ≤ R(f) ≤ R₀(f) ≤ D(f)` and `Q(f) ≤ Q_E(f) ≤ D(f)`. -/
theorem q_r_d_relations {n : ℕ} (f : BooleanFunction n) :
    (boundedErrorQuantumComplexity f ≤ randomizedComplexity (1 / 3) f ∧
      randomizedComplexity (1 / 3) f ≤ zeroErrorRandComplexity f ∧
      zeroErrorRandComplexity f ≤ DecisionTree.complexity f) ∧
    (boundedErrorQuantumComplexity f ≤ exactQuantumComplexity f ∧
      exactQuantumComplexity f ≤ DecisionTree.complexity f) :=
  ⟨⟨quantumQueryComplexity_le_randomizedComplexity (1 / 3) f,
    randomizedComplexity_le_zeroErrorRandComplexity f,
    zeroErrorRandComplexity_le_complexity f⟩,
   ⟨boundedErrorQuantumComplexity_le_exactQuantumComplexity f,
    exactQuantumComplexity_le_complexity f⟩⟩

/-- **Fact `fact:adeg-deg-d-relations`**:
`adeg(f) ≤ deg(f) ≤ D(f)` and `adeg(f) ≤ R(f)`. -/
theorem adeg_deg_d_relations {n : ℕ} (f : BooleanFunction n) :
    (approxDegree (1 / 3) f ≤ degree f ∧ degree f ≤ DecisionTree.complexity f) ∧
      approxDegree (1 / 3) f ≤ randomizedComplexity (1 / 3) f :=
  ⟨⟨approxDegree_le_degree, DecisionTree.degree_le_complexity f⟩,
   approxDegree_le_randomizedComplexity (1 / 3) f⟩

end ClassicalSimulation

/-! ### Polynomial method (`lem:adeg-q`) and restriction monotonicity -/

section PolynomialAndRestriction

/-- After `t` bit-oracle queries, every amplitude of `runQuantum U ψ₀ x t` is a complex function of
degree at most `t` on `{0,1}^n`. -/
private theorem amplitude_runQuantum_mem_lowDegree {n m : ℕ}
    (U : ℕ → QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)) (ψ₀ : QState n (Fin m)) (t : ℕ)
    (p : QBasis n (Fin m)) :
    (fun x : BitString n ↦ (runQuantum U ψ₀ x t).ofLp p) ∈ lowDegree ℂ (Fin n) t := by
  classical
  have hlin (L : QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)) (ψ : QState n (Fin m))
      (p : QBasis n (Fin m)) :
      (L ψ).ofLp p = ∑ q : QBasis n (Fin m),
        (L (EuclideanSpace.single q 1)).ofLp p * ψ.ofLp q := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (QBasis n (Fin m)) ℂ).sum_repr ψ]
    simp [map_sum, map_smul, mul_comm]
  induction t generalizing p with
  | zero => exact const_mem_lowDegree (R := ℂ) (ι := Fin n) 0 ((U 0 ψ₀).ofLp p)
  | succ t ih =>
    have h : (fun x : BitString n ↦ (runQuantum U ψ₀ x (t + 1)).ofLp p) =
        ∑ q : QBasis n (Fin m), fun x ↦
          (U (t + 1) (EuclideanSpace.single q 1)).ofLp p *
            (bitOracle x (runQuantum U ψ₀ x t)).ofLp q := by
      funext x
      have := hlin (U (t + 1)) (bitOracle x (runQuantum U ψ₀ x t)) p
      simpa only [runQuantum, Finset.sum_apply] using this
    rw [h]
    refine sum_mem_lowDegree univ fun q _ ↦ ?_
    refine Submodule.smul_mem _ ((U (t + 1) (EuclideanSpace.single q 1)).ofLp p) ?_
    rcases q with ⟨idx, b, w, out⟩
    cases idx with
    | none =>
      have h0 : (fun x : BitString n ↦ (bitOracle x (runQuantum U ψ₀ x t)).ofLp
          (none, b, w, out)) = fun x ↦ (runQuantum U ψ₀ x t).ofLp (none, b, w, out) :=
        funext fun x ↦ rfl
      rw [h0]
      exact lowDegree_mono (Nat.le_succ t) (ih (none, b, w, out))
    | some i =>
      have h1 : (fun x : BitString n ↦ (bitOracle x (runQuantum U ψ₀ x t)).ofLp
          (some i, b, w, out)) =
          (1 - fun x : BitString n ↦ bitVal ℂ (x i)) *
            (fun x ↦ (runQuantum U ψ₀ x t).ofLp (some i, b, w, out)) +
          (fun x : BitString n ↦ bitVal ℂ (x i)) *
            (fun x ↦ (runQuantum U ψ₀ x t).ofLp (some i, !b, w, out)) := by
        funext x
        simp only [bitOracle, LinearIsometryEquiv.piLpCongrLeft_apply, bitOraclePerm,
          Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        cases hxi : x i <;> simp [hxi]
      rw [h1]
      have hA := mul_mem_lowDegree (one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) i))
        (ih (some i, b, w, out))
      have hB := mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℂ) i)
        (ih (some i, !b, w, out))
      rw [Nat.add_comm 1 t] at hA hB
      exact Submodule.add_mem _ hA hB

/-- Acceptance probability after `T` queries has degree at most `2T`. -/
private theorem acceptProb_runQuantum_mem_lowDegree {n m : ℕ}
    (U : ℕ → QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)) (ψ₀ : QState n (Fin m)) (T : ℕ) :
    (fun x : BitString n ↦ acceptProb (runQuantum U ψ₀ x T)) ∈ lowDegree ℝ (Fin n) (2 * T) := by
  have h : (fun x : BitString n ↦ acceptProb (runQuantum U ψ₀ x T)) =
      ∑ p ∈ univ.filter (fun p : QBasis n (Fin m) ↦ p.2.2.2 = true),
        ((fun x ↦ ((runQuantum U ψ₀ x T).ofLp p).re) ^ 2 +
          (fun x ↦ ((runQuantum U ψ₀ x T).ofLp p).im) ^ 2) := by
    funext x
    simp only [acceptProb, Cslib.Quantum.measureProb, Finset.sum_apply, Pi.add_apply, Pi.pow_apply,
      Complex.sq_norm, Complex.normSq_apply]
    refine sum_congr rfl fun p _ ↦ by ring
  rw [h]
  exact sum_mem_lowDegree _ fun p _ ↦ Submodule.add_mem _
    (pow_mem_lowDegree (re_mem_lowDegree (amplitude_runQuantum_mem_lowDegree U ψ₀ T p)) 2)
    (pow_mem_lowDegree (im_mem_lowDegree (amplitude_runQuantum_mem_lowDegree U ψ₀ T p)) 2)

/-- `adeg_ε(f) ≤ 2 Q_ε(f)` for every `ε ≥ 0` (Beals–Buhrman–Cleve–Mosca–de Wolf 2001). -/
theorem approxDegree_le_two_mul_quantumQueryComplexity {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegree ε f ≤ 2 * quantumQueryComplexity ε f := by
  obtain ⟨m, hm, U, hU⟩ :=
    Nat.sInf_mem (s := { T : ℕ | QuantumComputes f ε T }) (exists_quantumComputes ε f)
  exact approxDegree_le_of_mem_lowDegree
    (acceptProb_runQuantum_mem_lowDegree U _ (quantumQueryComplexity ε f)) hU

/-- **Lemma `lem:adeg-q`** (Beals–Buhrman–Cleve–Mosca–de Wolf 2001):
`adeg(f) ≤ 2 Q(f)` and `deg(f) ≤ 2 Q_E(f)`. -/
theorem adeg_and_deg_le_two_mul_quantum {n : ℕ} (f : BooleanFunction n) :
    approxDegree (1 / 3) f ≤ 2 * boundedErrorQuantumComplexity f ∧
      degree f ≤ 2 * exactQuantumComplexity f := by
  refine ⟨approxDegree_le_two_mul_quantumQueryComplexity (1 / 3) f, ?_⟩
  have h := approxDegree_le_two_mul_quantumQueryComplexity 0 f
  rwa [approxDegree_zero] at h

/-- Restricting does not increase quantum query complexity `Q_ε(f)`. -/
theorem quantumQueryComplexity_comp_fill_le {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    quantumQueryComplexity ε (f ∘ ρ.fill) ≤ quantumQueryComplexity ε f := by
  classical
  set T := quantumQueryComplexity ε f
  obtain ⟨m, hm, U, hU⟩ :=
    Nat.sInf_mem (s := { T : ℕ | QuantumComputes f ε T }) (exists_quantumComputes ε f)
  -- Extend workspace to `W := Option (Fin n) × Fin m` with a backup slot for fixed indices.
  let W := Option (Fin n) × Fin m
  -- Pre-oracle involution: for fixed `ρ i = some c`, redirect query `some i` to `none` while
  -- XORing `c` into the target bit and saving `some i` in the backup slot.
  let ρPrePerm : Equiv.Perm (QBasis n W) :=
    { toFun := fun (q, b, (bk, w), out) ↦
        match q, bk with
        | some i, none =>
          match ρ i with
          | some c => (none, b ^^ c, (some i, w), out)
          | none => (some i, b, (none, w), out)
        | none, some i =>
          match ρ i with
          | some c => (some i, b ^^ c, (none, w), out)
          | none => (none, b, (some i, w), out)
        | _, _ => (q, b, (bk, w), out)
      invFun := fun (q, b, (bk, w), out) ↦
        match q, bk with
        | some i, none =>
          match ρ i with
          | some c => (none, b ^^ c, (some i, w), out)
          | none => (some i, b, (none, w), out)
        | none, some i =>
          match ρ i with
          | some c => (some i, b ^^ c, (none, w), out)
          | none => (none, b, (some i, w), out)
        | _, _ => (q, b, (bk, w), out)
      left_inv := fun ⟨q, b, ⟨bk, w⟩, out⟩ ↦ by
        cases q with
        | none =>
          cases bk with
          | none => rfl
          | some i =>
            dsimp only
            cases hρ : ρ i with
            | none => simp [hρ]
            | some c => simp [hρ]
        | some i =>
          cases bk with
          | none =>
            dsimp only
            cases hρ : ρ i with
            | none => simp [hρ]
            | some c => simp [hρ]
          | some j => rfl
      right_inv := fun ⟨q, b, ⟨bk, w⟩, out⟩ ↦ by
        cases q with
        | none =>
          cases bk with
          | none => rfl
          | some i =>
            dsimp only
            cases hρ : ρ i with
            | none => simp [hρ]
            | some c => simp [hρ]
        | some i =>
          cases bk with
          | none =>
            dsimp only
            cases hρ : ρ i with
            | none => simp [hρ]
            | some c => simp [hρ]
          | some j => rfl }
  -- Post-oracle involution: restores `some i` from the backup slot without XORing `c` again.
  let ρPostPerm : Equiv.Perm (QBasis n W) :=
    { toFun := fun (q, b, (bk, w), out) ↦
        match q, bk with
        | some i, none =>
          match ρ i with
          | some _ => (none, b, (some i, w), out)
          | none => (some i, b, (none, w), out)
        | none, some i =>
          match ρ i with
          | some _ => (some i, b, (none, w), out)
          | none => (none, b, (some i, w), out)
        | _, _ => (q, b, (bk, w), out)
      invFun := fun (q, b, (bk, w), out) ↦
        match q, bk with
        | some i, none =>
          match ρ i with
          | some _ => (none, b, (some i, w), out)
          | none => (some i, b, (none, w), out)
        | none, some i =>
          match ρ i with
          | some _ => (some i, b, (none, w), out)
          | none => (none, b, (some i, w), out)
        | _, _ => (q, b, (bk, w), out)
      left_inv := fun ⟨q, b, ⟨bk, w⟩, out⟩ ↦ by
        cases q with
        | none =>
          cases bk with
          | none => rfl
          | some i =>
            dsimp only
            cases hρ : ρ i <;> simp [hρ]
        | some i =>
          cases bk with
          | none =>
            dsimp only
            cases hρ : ρ i <;> simp [hρ]
          | some j => rfl
      right_inv := fun ⟨q, b, ⟨bk, w⟩, out⟩ ↦ by
        cases q with
        | none =>
          cases bk with
          | none => rfl
          | some i =>
            dsimp only
            cases hρ : ρ i <;> simp [hρ]
        | some i =>
          cases bk with
          | none =>
            dsimp only
            cases hρ : ρ i <;> simp [hρ]
          | some j => rfl }
  -- Lift each unitary `U t` to act on the `bk = none` slice and as identity on `bk = some _`.
  let slice (ψ : QState n W) : QState n (Fin m) :=
    WithLp.toLp 2 fun (q', b', w', out') ↦ ψ.ofLp (q', b', (none, w'), out')
  let liftU (V : QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)) : QState n W ≃ₗᵢ[ℂ] QState n W :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap :=
        { toFun := fun ψ ↦ WithLp.toLp 2 fun (q, b, (bk, w), out) ↦
            match bk with
            | none => (V (slice ψ)).ofLp (q, b, w, out)
            | some _ => ψ.ofLp (q, b, (bk, w), out)
          map_add' := fun ψ φ ↦ by
            ext ⟨q, b, ⟨bk, w⟩, out⟩
            cases bk with
            | none =>
              have hadd : slice (ψ + φ) = slice ψ + slice φ := rfl
              change (V (slice (ψ + φ))).ofLp (q, b, w, out) =
                (V (slice ψ)).ofLp (q, b, w, out) + (V (slice φ)).ofLp (q, b, w, out)
              rw [hadd, map_add]
              rfl
            | some _ => rfl
          map_smul' := fun c ψ ↦ by
            ext ⟨q, b, ⟨bk, w⟩, out⟩
            cases bk with
            | none =>
              have hsm : slice (c • ψ) = c • slice ψ := rfl
              change (V (slice (c • ψ))).ofLp (q, b, w, out) =
                c * (V (slice ψ)).ofLp (q, b, w, out)
              rw [hsm, map_smul]
              rfl
            | some _ => rfl }
        norm_map' := fun ψ ↦ by
          have hsq :
              ‖(WithLp.toLp 2 fun (q, b, (bk, w), out) ↦
                match bk with
                | none => (V (slice ψ)).ofLp (q, b, w, out)
                | some _ => ψ.ofLp (q, b, (bk, w), out) : QState n W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            have hsplit (F : QBasis n W → ℝ) :
                ∑ p : QBasis n W, F p =
                  (∑ p : QBasis n (Fin m), F (p.1, p.2.1, (none, p.2.2.1), p.2.2.2)) +
                  ∑ p ∈ univ.filter (fun p : QBasis n W ↦ p.2.2.1.1 ≠ none), F p := by
              rw [← sum_filter_add_sum_filter_not (s := univ)
                (fun p : QBasis n W ↦ p.2.2.1.1 = none)]
              congr 1
              · refine sum_bij'
                  (fun p _ ↦ (p.1, p.2.1, p.2.2.1.2, p.2.2.2))
                  (fun p _ ↦ (p.1, p.2.1, (none, p.2.2.1), p.2.2.2))
                  (fun _ _ ↦ mem_univ _)
                  (fun _ _ ↦ by simp)
                  (fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ by
                    have hbk : bk = none := (mem_filter.mp hp).2
                    subst hbk; rfl)
                  (fun _ _ ↦ rfl)
                  (fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ by
                    have hbk : bk = none := (mem_filter.mp hp).2
                    subst hbk; rfl)
            rw [hsplit, hsplit]
            congr 1
            · have hV := congrArg (· ^ 2) (V.norm_map (slice ψ))
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hV
              exact hV
            · refine sum_congr rfl fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ ?_
              cases bk with
              | none => exact absurd rfl (mem_filter.mp hp).2
              | some _ => rfl
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
      (LinearMap.injective_iff_surjective.mp (LinearIsometry.injective _))
  let Ppre : QState n W ≃ₗᵢ[ℂ] QState n W :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ρPrePerm
  let Ppost : QState n W ≃ₗᵢ[ℂ] QState n W :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ρPostPerm
  let U' : ℕ → QState n W ≃ₗᵢ[ℂ] QState n W := fun t ↦
    if t = 0 then
      if T = 0 then liftU (U 0) else (liftU (U 0)).trans Ppre
    else if t < T then
      (Ppost.trans (liftU (U t))).trans Ppre
    else if t = T then
      Ppost.trans (liftU (U T))
    else LinearIsometryEquiv.refl ℂ _
  let embed (φ : QState n (Fin m)) : QState n W :=
    WithLp.toLp 2 fun (q, b, (bk, w), out) ↦
      match bk with
      | none => φ.ofLp (q, b, w, out)
      | some _ => 0
  have hlift_embed (V : QState n (Fin m) ≃ₗᵢ[ℂ] QState n (Fin m)) (φ : QState n (Fin m)) :
      liftU V (embed φ) = embed (V φ) := by
    ext ⟨q, b, ⟨bk, w⟩, out⟩
    cases bk with
    | none => rfl
    | some _ => rfl
  have horacle_embed (x : BitString n) (φ : QState n (Fin m)) :
      Ppost (bitOracle x (Ppre (embed φ))) = embed (bitOracle (ρ.fill x) φ) := by
    ext ⟨q, b, ⟨bk, w⟩, out⟩
    simp only [Ppre, Ppost, bitOracle, LinearIsometryEquiv.piLpCongrLeft_apply]
    cases bk with
    | none =>
      cases q with
      | none => rfl
      | some i =>
        cases hρ : ρ i with
        | none =>
          simp [ρPrePerm, ρPostPerm, bitOraclePerm, embed, hρ]
        | some c =>
          simp [ρPrePerm, ρPostPerm, bitOraclePerm, embed, hρ]
    | some j =>
      cases q with
      | none =>
        cases hρ : ρ j with
        | none => simp [ρPrePerm, ρPostPerm, bitOraclePerm, embed, hρ]
        | some c => simp [ρPrePerm, ρPostPerm, bitOraclePerm, embed, hρ]
      | some i =>
        simp [ρPrePerm, ρPostPerm, bitOraclePerm, embed]
  have hinit : embed (Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false)) =
      Cslib.Quantum.ket (none, false, (none, ⟨0, hm⟩), false) := by
    ext ⟨q, b, ⟨bk, w⟩, out⟩
    cases bk with
    | none =>
      simp only [embed, Cslib.Quantum.ket_apply]
      by_cases h : (q, b, w, out) = (none, false, ⟨0, hm⟩, false)
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
      · have h2 : (q, b, ((none : Option (Fin n)), w), out) ≠
            (none, false, ((none : Option (Fin n)), ⟨0, hm⟩), false) := fun h' ↦
          h (by cases h'; rfl)
        simp [h, h2]
    | some j =>
      have h2 : (q, b, (some j, w), out) ≠ (none, false, (none, ⟨0, hm⟩), false) := fun h' ↦ by
        cases h'
      simp [embed, Cslib.Quantum.ket_apply, h2]
  have hrun (x : BitString n) :
      runQuantum U' (Cslib.Quantum.ket (none, false, (none, ⟨0, hm⟩), false)) x T =
        embed (runQuantum U (Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false)) (ρ.fill x) T) := by
    rw [← hinit]
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · rw [hT0]
      simp [runQuantum, U', hT0, hlift_embed]
    · have hinv (t : ℕ) (ht : t < T) :
          runQuantum U' (embed (Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false))) x t =
            Ppre (embed (runQuantum U (Cslib.Quantum.ket (none, false, ⟨0, hm⟩, false))
              (ρ.fill x) t)) := by
        induction t with
        | zero =>
          have hne : T ≠ 0 := by omega
          simp [runQuantum, U', hne, hlift_embed]
        | succ t ih =>
          have ht' : t < T := by omega
          simp only [runQuantum, U', Nat.succ_ne_zero, ↓reduceIte, ht, ih ht',
            LinearIsometryEquiv.trans_apply, horacle_embed, hlift_embed]
      obtain ⟨k, hk⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
      have hlt : k < T := by omega
      conv_lhs => rw [hk]
      conv_rhs => rw [hk]
      simp only [runQuantum, hinv k hlt]
      have hUT : U' (k + 1) = Ppost.trans (liftU (U T)) := by
        simp [U', hk]
      rw [hUT, LinearIsometryEquiv.trans_apply, horacle_embed, hlift_embed, hk]
  have hprob (φ : QState n (Fin m)) : acceptProb (embed φ) = acceptProb φ := by
    simp only [acceptProb, Cslib.Quantum.measureProb]
    rw [← sum_filter_add_sum_filter_not (s := univ.filter fun p : QBasis n W ↦ p.2.2.2 = true)
      (fun p ↦ p.2.2.1.1 = none)]
    have hzero :
        ∑ p ∈ (univ.filter fun p : QBasis n W ↦ p.2.2.2 = true).filter
            (fun p ↦ ¬ p.2.2.1.1 = none), ‖(embed φ).ofLp p‖ ^ 2 = 0 := by
      refine sum_eq_zero fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ ?_
      cases bk with
      | none => exact absurd rfl (mem_filter.mp hp).2
      | some _ => simp [embed]
    rw [hzero, add_zero]
    refine sum_bij'
      (fun p _ ↦ (p.1, p.2.1, p.2.2.1.2, p.2.2.2))
      (fun p _ ↦ (p.1, p.2.1, (none, p.2.2.1), p.2.2.2))
      (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hp).1).2⟩)
      (fun p hp ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
      (fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ by
        have hbk : bk = none := (mem_filter.mp hp).2
        subst hbk; rfl)
      (fun _ _ ↦ rfl)
      (fun ⟨q, b, ⟨bk, w⟩, out⟩ hp ↦ by
        have hbk : bk = none := (mem_filter.mp hp).2
        subst hbk; rfl)
  refine Nat.sInf_le ?_
  refine quantumComputes_of_equiv (W := W) (none, ⟨0, hm⟩) U' fun x ↦ ?_
  rw [hrun x, hprob]
  exact hU (ρ.fill x)

/-- Restriction monotonicity for exact quantum query complexity: `Q_E(f|_ρ) ≤ Q_E(f)`. -/
theorem exactQuantumComplexity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    exactQuantumComplexity (f ∘ ρ.fill) ≤ exactQuantumComplexity f :=
  quantumQueryComplexity_comp_fill_le 0 f ρ

/-- Restriction monotonicity for bounded-error quantum query complexity: `Q(f|_ρ) ≤ Q(f)`. -/
theorem boundedErrorQuantumComplexity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    boundedErrorQuantumComplexity (f ∘ ρ.fill) ≤ boundedErrorQuantumComplexity f :=
  quantumQueryComplexity_comp_fill_le (1 / 3 : ℝ≥0) f ρ

end PolynomialAndRestriction

end Papers.arxiv_2602_00754
