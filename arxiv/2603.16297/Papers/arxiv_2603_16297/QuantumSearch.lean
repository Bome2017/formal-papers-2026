module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Equi, Md Rabiul Islam Khan, Veli
   Mäkinen, "Quantum Pattern Matching in Generalised Degenerate Strings", arXiv:2603.16297,
   https://arxiv.org/abs/2603.16297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16297.QuantumCombinators
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Perturbation Lemma, Amplified Grover `OR` Search, and OR Combination

Lifts `Cslib.Quantum.run`, `Cslib.Quantum.orStage`, and `Cslib.Quantum.twice`
(`CslibFrontier.Computability.QueryComplexity.Quantum.{UnknownSearch,Composition}`) into the
compositional Word-QRAM `QueryProg` algebra from `QuantumCombinators.lean`, enabling arbitrarily
nested Grover searches with approximate inner oracles and sequential OR composition.

## Main definitions

* `SearchWork`: workspace structure pairing an inner-oracle register `W_in` with a lifted search
  register `Fin K × Bool × W_alg`.
* `embedParkedState`, `liftStateUnitary`, `liftOracleProg`, `liftSearchProg`: embedding and lifting
  any `Cslib.Quantum.run` algorithm into `QueryProg`.
* `IterTwiceWork`, `iterTwiceAlg`, `iterTwiceInit`, `iterTwiceAccept`, `iterTwiceBase`: `2^d`-fold
  amplification of `Cslib.Quantum.orStage` via iterated `Cslib.Quantum.twice`.
* `groverOrProg`, `groverOrInit`, `groverOrAcc`: nested Grover `OR` search combinator over `Fin K`.
* `muxCtrlPhaseProg`: multiplexed cleanly uncomputed phase oracle for nested search.
* `orCombineProg`, `orCombineAccept`: sequential OR composition of two independent `QueryProg`
  decision procedures.

## Main results

* `norm_liftSearchProg_sub_ideal_le`: unitary hybrid perturbation bound `T * η * ‖ψ₀‖`.
* `measureProb_run_iterTwice`, `iterTwice_prob_bounds`: exact `1 - (1 - p)^(2^d)` amplification and
  one-sided error `(9 / 16)^(2^d)` on `true`, `0` on `false`.
* `groverOrProg_norm_sub_ideal`, `groverOrProg_computesAmp`: ket-distance and amplitude-error
  guarantees for nested Grover `OR` search with approximate inner oracles.
* `groverOrProg_muxCtrlPhase_computesAmp`, `groverOrProg_muxCtrlPhase_norm_sub_ideal`: end-to-end
  nested search bounds with multiplexed cleanly uncomputed subprograms.
* `abs_measureProb_orCombine_sub_le`, `abs_measureProb_orCombine_grover_sub_le`: probability
  guarantees for sequential OR composition.
-/

public section

namespace Papers.arxiv_2603_16297

open Finset Real Cslib.Quantum

/-! ### Search Workspace Structure and Hybrid Perturbation Lemma -/

section HybridPerturbation

/-- Workspace of a lifted `Cslib.Quantum.run` search algorithm, pairing inner-oracle workspace
`W_in` with the outer search register `Fin K × Bool × W_alg`. -/
@[ext]
structure SearchWork (W_in : Type*) (K : ℕ) (W_alg : Type*) where
  /-- Inner oracle workspace register. -/
  inner : W_in
  /-- Outer search state register `(queryIndex, phaseBit, ancilla)`. -/
  state : Fin K × Bool × W_alg

/-- Equivalence between `SearchWork W_in K W_alg` and `W_in × (Fin K × Bool × W_alg)`. -/
@[expose] def SearchWork.equiv {W_in W_alg : Type*} {K : ℕ} :
    SearchWork W_in K W_alg ≃ W_in × (Fin K × Bool × W_alg) where
  toFun w := (w.inner, w.state)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSearchWork {W_in W_alg : Type*} {K : ℕ}
    [Fintype W_in] [Fintype W_alg] : Fintype (SearchWork W_in K W_alg) :=
  Fintype.ofEquiv _ SearchWork.equiv.symm

instance instDecidableEqSearchWork {W_in W_alg : Type*} {K : ℕ}
    [DecidableEq W_in] [DecidableEq W_alg] : DecidableEq (SearchWork W_in K W_alg) :=
  Equiv.decidableEq SearchWork.equiv

/-- Embed a `Cslib.Quantum.State K W_alg` vector into the parked clean subspace
`|none, 0, ⟨init_in, ·⟩⟩` of `ValueState (Option ι) V (SearchWork W_in K W_alg)`. -/
noncomputable def embedParkedState {ι V W_in W_alg : Type*} {K : ℕ}
    [DecidableEq V] [Zero V] [DecidableEq W_in]
    (init_in : W_in) (ψ : State K W_alg) :
    ValueState (Option ι) V (SearchWork W_in K W_alg) :=
  WithLp.toLp 2 fun (idx, v, w) =>
    if idx = none ∧ v = 0 ∧ w.inner = init_in then ψ.ofLp w.state else 0

theorem embedParkedState_apply {ι V W_in W_alg : Type*} {K : ℕ}
    [DecidableEq V] [Zero V] [DecidableEq W_in]
    (init_in : W_in) (ψ : State K W_alg)
    (idx : Option ι) (v : V) (w : SearchWork W_in K W_alg) :
    (embedParkedState init_in ψ).ofLp (idx, v, w) =
      if idx = none ∧ v = 0 ∧ w.inner = init_in then ψ.ofLp w.state else 0 := by rfl

theorem embedParkedState_ket {ι V W_in W_alg : Type*} {K : ℕ}
    [DecidableEq ι] [DecidableEq V] [Zero V] [DecidableEq W_in] [DecidableEq W_alg]
    (init_in : W_in) (q : Fin K × Bool × W_alg) :
    embedParkedState (ι := ι) (V := V) init_in (ket q) = ket (none, 0, ⟨init_in, q⟩) := by
  ext ⟨idx, v, ⟨w_in, q'⟩⟩
  by_cases h : idx = none ∧ v = 0 ∧ w_in = init_in
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [embedParkedState_apply, ket_apply]
  · have hne : (idx, v, (⟨w_in, q'⟩ : SearchWork W_in K W_alg)) ≠ (none, 0, ⟨init_in, q⟩) := by
      intro heq
      apply h
      exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq,
        congrArg (fun p => p.2.2.inner) heq⟩
    simp [embedParkedState_apply, ket_apply, h, hne]

private def searchStateEquiv {ι V W_in W_alg : Type*} {K : ℕ} :
    (Option ι × V × SearchWork W_in K W_alg) ≃
      (Fin K × Bool × W_alg) × (Option ι × V × W_in) where
  toFun := fun (idx, v, w) => (w.state, (idx, v, w.inner))
  invFun := fun (q, (idx, v, w_in)) => (idx, v, ⟨w_in, q⟩)
  left_inv := fun (_, _, ⟨_, _⟩) => rfl
  right_inv := fun (_, (_, _, _)) => rfl

theorem norm_embedParkedState {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [DecidableEq V] [Zero V]
    [Fintype W_in] [DecidableEq W_in] [Fintype W_alg]
    (init_in : W_in) (ψ : State K W_alg) :
    ‖embedParkedState (ι := ι) (V := V) init_in ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedParkedState (ι := ι) (V := V) init_in ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsplit :
        ∑ p : Option ι × V × SearchWork W_in K W_alg,
            ‖(embedParkedState (ι := ι) (V := V) init_in ψ).ofLp p‖ ^ 2 =
          ∑ q : Fin K × Bool × W_alg, ∑ s : Option ι × V × W_in,
            ‖(embedParkedState (ι := ι) (V := V) init_in ψ).ofLp
              (s.1, s.2.1, ⟨s.2.2, q⟩)‖ ^ 2 :=
      (Fintype.sum_equiv searchStateEquiv _ (fun p =>
        ‖(embedParkedState (ι := ι) (V := V) init_in ψ).ofLp
          (p.2.1, p.2.2.1, ⟨p.2.2.2, p.1⟩)‖ ^ 2)
        fun ⟨_, _, ⟨_, _⟩⟩ => rfl).trans (Fintype.sum_prod_type _)
    rw [hsplit]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (none, 0, init_in)]
    · simp [embedParkedState_apply]
    · intro s _ hs
      have hnot : ¬ (s.1 = none ∧ s.2.1 = 0 ∧ s.2.2 = init_in) := by
        rintro ⟨h1, h2, h3⟩
        apply hs
        rcases s with ⟨s1, s2, s3⟩
        simp only at h1 h2 h3
        subst h1; subst h2; subst h3; rfl
      simp [embedParkedState_apply, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift a unitary `U : State K W_alg ≃ₗᵢ[ℂ] State K W_alg` to act on the `state` register of
`ValueState (Option ι) V (SearchWork W_in K W_alg)`. -/
noncomputable def liftStateUnitary {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [Fintype W_in] [Fintype W_alg]
    (U : State K W_alg ≃ₗᵢ[ℂ] State K W_alg) :
    ValueState (Option ι) V (SearchWork W_in K W_alg) ≃ₗᵢ[ℂ]
      ValueState (Option ι) V (SearchWork W_in K W_alg) :=
  let e : (Option ι × V × SearchWork W_in K W_alg) ≃
      (Option ι × V × W_in) × (Fin K × Bool × W_alg) :=
    { toFun := fun (idx, v, w) => ((idx, v, w.inner), w.state)
      invFun := fun ((idx, v, w_in), q) => (idx, v, ⟨w_in, q⟩)
      left_inv := fun (_, _, ⟨_, _⟩) => rfl
      right_inv := fun ((_, _, _), _) => rfl }
  let L : EuclideanSpace ℂ ((Option ι × V × W_in) × (Fin K × Bool × W_alg)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Option ι × V × W_in) × (Fin K × Bool × W_alg)) :=
    { toFun := fun φ => WithLp.toLp 2 fun (s, q) =>
        (U (WithLp.toLp 2 fun q' => φ.ofLp (s, q'))).ofLp q
      invFun := fun φ => WithLp.toLp 2 fun (s, q) =>
        (U.symm (WithLp.toLp 2 fun q' => φ.ofLp (s, q'))).ofLp q
      map_add' := fun φ₁ φ₂ => by
        ext ⟨s, q⟩
        have h : (WithLp.toLp 2 fun q' => φ₁.ofLp (s, q') + φ₂.ofLp (s, q')) =
            (WithLp.toLp 2 fun q' => φ₁.ofLp (s, q')) +
              (WithLp.toLp 2 fun q' => φ₂.ofLp (s, q')) := rfl
        change (U (WithLp.toLp 2 fun q' => φ₁.ofLp (s, q') + φ₂.ofLp (s, q'))).ofLp q = _
        rw [h, map_add]
        rfl
      map_smul' := fun c φ => by
        ext ⟨s, q⟩
        have h : (WithLp.toLp 2 fun q' => c * φ.ofLp (s, q')) =
            c • (WithLp.toLp 2 fun q' => φ.ofLp (s, q')) := rfl
        change (U (WithLp.toLp 2 fun q' => c * φ.ofLp (s, q'))).ofLp q = _
        rw [h, map_smul]
        rfl
      left_inv := fun φ => by
        ext ⟨s, q⟩
        have h : (WithLp.toLp 2 fun q' =>
            (U (WithLp.toLp 2 fun q'' => φ.ofLp (s, q''))).ofLp q') =
            U (WithLp.toLp 2 fun q'' => φ.ofLp (s, q'')) := rfl
        simp [h]
      right_inv := fun φ => by
        ext ⟨s, q⟩
        have h : (WithLp.toLp 2 fun q' =>
            (U.symm (WithLp.toLp 2 fun q'' => φ.ofLp (s, q''))).ofLp q') =
            U.symm (WithLp.toLp 2 fun q'' => φ.ofLp (s, q'')) := rfl
        simp [h]
      norm_map' := fun φ => by
        have hsq : ‖(WithLp.toLp 2 fun (s, q) =>
            (U (WithLp.toLp 2 fun q' => φ.ofLp (s, q'))).ofLp q :
            EuclideanSpace ℂ ((Option ι × V × W_in) × (Fin K × Bool × W_alg)))‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          rw [Fintype.sum_prod_type]
          conv_rhs => rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← EuclideanSpace.norm_sq_eq, U.norm_map, EuclideanSpace.norm_sq_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (L.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm))

theorem liftStateUnitary_embedParkedState {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [DecidableEq V] [Zero V]
    [Fintype W_in] [DecidableEq W_in] [Fintype W_alg]
    (U : State K W_alg ≃ₗᵢ[ℂ] State K W_alg) (init_in : W_in) (ψ : State K W_alg) :
    liftStateUnitary (ι := ι) (V := V) U (embedParkedState init_in ψ) =
      embedParkedState init_in (U ψ) := by
  ext ⟨idx, v, ⟨w_in, q⟩⟩
  simp only [liftStateUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk]
  by_cases h : idx = none ∧ v = 0 ∧ w_in = init_in
  · rcases h with ⟨h1, h2, h3⟩
    have hEq : (WithLp.toLp 2 fun q' =>
        (embedParkedState (ι := ι) (V := V) init_in ψ).ofLp (idx, v, ⟨w_in, q'⟩)) = ψ := by
      ext q'; simp [embedParkedState_apply, h1, h2, h3]
    change (U (WithLp.toLp 2 fun q' =>
      (embedParkedState (ι := ι) (V := V) init_in ψ).ofLp (idx, v, ⟨w_in, q'⟩))).ofLp q = _
    rw [hEq, embedParkedState_apply]
    simp [h1, h2, h3]
  · have hEq : (WithLp.toLp 2 fun q' =>
        (embedParkedState (ι := ι) (V := V) init_in ψ).ofLp (idx, v, ⟨w_in, q'⟩)) =
        (0 : State K W_alg) := by
      ext q'; simp [embedParkedState_apply, h]
    change (U (WithLp.toLp 2 fun q' =>
      (embedParkedState (ι := ι) (V := V) init_in ψ).ofLp (idx, v, ⟨w_in, q'⟩))).ofLp q = _
    rw [hEq, map_zero, embedParkedState_apply]
    simp [h]

/-- Equivalence rearranging `(W_in × (Fin K × Bool)) × W_alg` to `SearchWork W_in K W_alg`. -/
private def oracleFrameEquiv {W_in W_alg : Type*} {K : ℕ} :
    (W_in × (Fin K × Bool)) × W_alg ≃ SearchWork W_in K W_alg where
  toFun := fun ((w_in, (k, b)), w_alg) => ⟨w_in, (k, b, w_alg)⟩
  invFun := fun w => ((w.inner, (w.state.1, w.state.2.1)), w.state.2.2)
  left_inv := fun ((_, (_, _)), _) => rfl
  right_inv := fun ⟨_, (_, _, _)⟩ => rfl

/-- Frame an inner phase-oracle program `O : QueryProg ι V (W_in × (Fin K × Bool))` over `W_alg`
into `SearchWork W_in K W_alg`. -/
noncomputable def liftOracleProg {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in] [Fintype W_alg]
    (O : QueryProg ι V (W_in × (Fin K × Bool))) :
    QueryProg ι V (SearchWork W_in K W_alg) :=
  (O.frame W_alg).relabel oracleFrameEquiv

@[simp]
theorem queries_liftOracleProg {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in] [Fintype W_alg]
    (O : QueryProg ι V (W_in × (Fin K × Bool))) :
    (liftOracleProg (W_alg := W_alg) O).queries = O.queries := by
  rw [liftOracleProg, QueryProg.queries_relabel, QueryProg.queries_frame]

/-- Abstract coordinate-product norm bound used to keep `norm_liftOracleProg_sub_phaseOracle_le`
fast and immune to `whnf` blowup. -/
private theorem norm_le_of_coord_mul {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [Fintype W_in] [Fintype W_alg]
    (Δ : ValueState (Option ι) V (SearchWork W_in K W_alg))
    (ψ : State K W_alg)
    (E : Fin K → Bool → ValueState (Option ι) V (W_in × (Fin K × Bool)))
    {η : ℝ} (hη : 0 ≤ η)
    (hE : ∀ k b, ‖E k b‖ ≤ η)
    (hcoord : ∀ (idx : Option ι) (v : V) (w_in : W_in) (k : Fin K) (b : Bool) (w_alg : W_alg),
      Δ.ofLp (idx, v, ⟨w_in, (k, b, w_alg)⟩) =
        ψ.ofLp (k, b, w_alg) * (E k b).ofLp (idx, v, (w_in, (k, b)))) :
    ‖Δ‖ ≤ η * ‖ψ‖ := by
  have hsq : ‖Δ‖ ^ 2 ≤ (η * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hsplit :
        ∑ p : Option ι × V × SearchWork W_in K W_alg, ‖Δ.ofLp p‖ ^ 2 =
          ∑ q : Fin K × Bool × W_alg, ∑ s : Option ι × V × W_in,
            ‖Δ.ofLp (s.1, s.2.1, ⟨s.2.2, q⟩)‖ ^ 2 :=
      (Fintype.sum_equiv searchStateEquiv _ (fun p => ‖Δ.ofLp (p.2.1, p.2.2.1, ⟨p.2.2.2, p.1⟩)‖ ^ 2)
        fun ⟨_, _, ⟨_, _⟩⟩ => rfl).trans (Fintype.sum_prod_type _)
    rw [hsplit]
    refine Finset.sum_le_sum fun ⟨k, b, w_alg⟩ _ => ?_
    have hterm : ∀ s : Option ι × V × W_in,
        ‖Δ.ofLp (s.1, s.2.1, ⟨s.2.2, (k, b, w_alg)⟩)‖ ^ 2 =
          ‖ψ.ofLp (k, b, w_alg)‖ ^ 2 * ‖(E k b).ofLp (s.1, s.2.1, (s.2.2, (k, b)))‖ ^ 2 := by
      rintro ⟨idx, v, w_in⟩
      rw [hcoord idx v w_in k b w_alg, norm_mul, mul_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le :
        ∑ s : Option ι × V × W_in, ‖(E k b).ofLp (s.1, s.2.1, (s.2.2, (k, b)))‖ ^ 2 ≤ η ^ 2 := by
      have hsub :
          ∑ s : Option ι × V × W_in, ‖(E k b).ofLp (s.1, s.2.1, (s.2.2, (k, b)))‖ ^ 2 ≤
            ‖E k b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let emb : (Option ι × V × W_in) ↪ (Option ι × V × W_in × (Fin K × Bool)) :=
          ⟨fun s => (s.1, s.2.1, (s.2.2, (k, b))), fun s₁ s₂ h => by
            rcases s₁ with ⟨a1, b1, c1⟩; rcases s₂ with ⟨a2, b2, c2⟩
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, _⟩; rfl⟩
        calc
          ∑ s : Option ι × V × W_in, ‖(E k b).ofLp (emb s)‖ ^ 2
            = ∑ p ∈ Finset.univ.map emb, ‖(E k b).ofLp p‖ ^ 2 :=
              (Finset.sum_map Finset.univ emb (fun p => ‖(E k b).ofLp p‖ ^ 2)).symm
          _ ≤ ∑ p : Option ι × V × W_in × (Fin K × Bool), ‖(E k b).ofLp p‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) (hE k b) 2)
    calc
      ‖ψ.ofLp (k, b, w_alg)‖ ^ 2 * _ ≤ ‖ψ.ofLp (k, b, w_alg)‖ ^ 2 * η ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = η ^ 2 * ‖ψ.ofLp (k, b, w_alg)‖ ^ 2 := mul_comm _ _
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).mp hsq

/-- On any parked state `embedParkedState init_in ψ`, if `O` approximates `phaseOracle f` with
per-basis-state error `≤ η` on `|none, 0, (init_in, (k, b))⟩` and preserves `(k, b)` diagonally,
then `liftOracleProg O` approximates `phaseOracle f` with norm error `≤ η * ‖ψ‖`. -/
theorem norm_liftOracleProg_sub_phaseOracle_le {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W_in] [DecidableEq W_in] [Fintype W_alg]
    (O : QueryProg ι V (W_in × (Fin K × Bool)))
    (x : ι → V) (init_in : W_in) (f : Fin K → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hO : ∀ (k : Fin K) (b : Bool),
      ‖O.eval x (ket (none, 0, (init_in, (k, b)))) -
          (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init_in, (k, b)))‖ ≤ η)
    (hO_diag : ∀ (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w_in : W_in)
      (k' : Fin K) (b' : Bool), (k', b') ≠ (k, b) →
      (O.eval x (ket (none, 0, (init_in, (k, b))))).ofLp (idx, v, (w_in, (k', b'))) = 0)
    (ψ : State K W_alg) :
    ‖(liftOracleProg O).eval x (embedParkedState init_in ψ) -
        embedParkedState init_in (phaseOracle f ψ)‖ ≤ η * ‖ψ‖ := by
  classical
  let E : Fin K → Bool → ValueState (Option ι) V (W_in × (Fin K × Bool)) :=
    fun k b => O.eval x (ket (none, 0, (init_in, (k, b)))) -
      (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init_in, (k, b)))
  have hdecomp : embedParkedState (ι := ι) (V := V) init_in ψ =
      ∑ q : Fin K × Bool × W_alg, ψ.ofLp q • ket ((none : Option ι), (0 : V), ⟨init_in, q⟩) := by
    ext ⟨idx, v, ⟨w_in, q⟩⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, embedParkedState_apply]
    by_cases h : idx = none ∧ v = 0 ∧ w_in = init_in
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq'.symm]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun q' _ => ?_
      have hne : (idx, v, (⟨w_in, q⟩ : SearchWork W_in K W_alg)) ≠ (none, 0, ⟨init_in, q'⟩) := by
        intro heq; apply h
        exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq,
          congrArg (fun p => p.2.2.inner) heq⟩
      simp [hne]
  have hket_act : ∀ (q : Fin K × Bool × W_alg),
      (liftOracleProg O).eval x (ket ((none : Option ι), (0 : V), ⟨init_in, q⟩)) =
        QueryProg.relabelUnitary oracleFrameEquiv
          (QueryProg.embedSliceG q.2.2
            (O.eval x (ket ((none : Option ι), (0 : V), (init_in, (q.1, q.2.1)))))) := by
    rintro ⟨k, b, w_alg⟩
    simp only [liftOracleProg, QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply]
    have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) oracleFrameEquiv).symm
        (ket ((none : Option ι), (0 : V), (⟨init_in, (k, b, w_alg)⟩ : SearchWork W_in K W_alg))) =
        QueryProg.embedSliceG w_alg (ket ((none : Option ι), (0 : V), (init_in, (k, b)))) := by
      rw [QueryProg.embedSliceG_ket]
      apply (QueryProg.relabelUnitary oracleFrameEquiv).injective
      rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
      rfl
    rw [h1, QueryProg.eval_frame_embedSliceG]
  refine norm_le_of_coord_mul _ ψ E hη hO ?_
  intro idx v w_in k b w_alg
  rw [WithLp.ofLp_sub, Pi.sub_apply, hdecomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum :
      ∑ q : Fin K × Bool × W_alg,
        (((liftOracleProg O).eval x)
          (ψ.ofLp q • ket ((none : Option ι), (0 : V), ⟨init_in, q⟩))).ofLp
            (idx, v, ⟨w_in, (k, b, w_alg)⟩) =
        ψ.ofLp (k, b, w_alg) *
          (O.eval x (ket (none, 0, (init_in, (k, b))))).ofLp (idx, v, (w_in, (k, b))) := by
    rw [Finset.sum_eq_single (k, b, w_alg)]
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, hket_act]
      simp [QueryProg.relabelUnitary_apply, oracleFrameEquiv, QueryProg.embedSliceG_apply]
    · rintro ⟨k', b', w'⟩ _ hne
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hket_act]
      simp only [QueryProg.relabelUnitary_apply, oracleFrameEquiv, Equiv.coe_fn_symm_mk,
        QueryProg.embedSliceG_apply]
      by_cases hw : w_alg = w'
      · subst hw
        have hkb : (k, b) ≠ (k', b') := by
          intro heq; apply hne
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        simp [hO_diag k' b' idx v w_in k b hkb]
      · simp [hw]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, embedParkedState_apply, phaseOracle_apply]
  simp only [E, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : idx = none ∧ v = 0 ∧ w_in = init_in
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    ring
  · have hne : (idx, v, w_in, k, b) ≠ (none, 0, init_in, k, b) := by
      intro heq; apply h
      exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq,
        congrArg (fun p => p.2.2.1) heq⟩
    simp [h, hne]

/-- Lift a `T`-query algorithm `U : ℕ → State K W_alg →ₗᵢ[ℂ] State K W_alg` to run inside
`QueryProg` using an approximate phase oracle `O : QueryProg ι V (W_in × (Fin K × Bool))`. -/
noncomputable def liftSearchProg {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in] [Fintype W_alg]
    (U : ℕ → State K W_alg →ₗᵢ[ℂ] State K W_alg)
    (O : QueryProg ι V (W_in × (Fin K × Bool))) :
    ℕ → QueryProg ι V (SearchWork W_in K W_alg)
  | 0 => QueryProg.ofUnitary (liftStateUnitary (linearIsometryToEquiv (U 0)))
  | T + 1 =>
    ((liftSearchProg U O T).comp (liftOracleProg O)).comp
      (QueryProg.ofUnitary (liftStateUnitary (linearIsometryToEquiv (U (T + 1)))))

@[simp]
theorem queries_liftSearchProg {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in] [Fintype W_alg]
    (U : ℕ → State K W_alg →ₗᵢ[ℂ] State K W_alg)
    (O : QueryProg ι V (W_in × (Fin K × Bool))) (T : ℕ) :
    (liftSearchProg U O T).queries = T * O.queries := by
  induction T with
  | zero => simp [liftSearchProg]
  | succ T ih =>
    simp only [liftSearchProg, QueryProg.queries_comp, QueryProg.queries_ofUnitary,
      queries_liftOracleProg, ih, add_zero, Nat.succ_mul]

/-- **Unitary Hybrid Perturbation Lemma**: executing `liftSearchProg U O T` with an
`η`-approximate diagonal phase oracle `O` stays within norm `T * η * ‖ψ₀‖` of the ideal
`Cslib.Quantum.run U ψ₀ f T` state embedded in the clean parked subspace. -/
theorem norm_liftSearchProg_sub_ideal_le {ι V W_in W_alg : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W_in] [DecidableEq W_in] [Fintype W_alg]
    (U : ℕ → State K W_alg →ₗᵢ[ℂ] State K W_alg)
    (O : QueryProg ι V (W_in × (Fin K × Bool)))
    (x : ι → V) (init_in : W_in) (f : Fin K → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hO : ∀ (k : Fin K) (b : Bool),
      ‖O.eval x (ket (none, 0, (init_in, (k, b)))) -
          (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init_in, (k, b)))‖ ≤ η)
    (hO_diag : ∀ (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w_in : W_in)
      (k' : Fin K) (b' : Bool), (k', b') ≠ (k, b) →
      (O.eval x (ket (none, 0, (init_in, (k, b))))).ofLp (idx, v, (w_in, (k', b'))) = 0)
    (ψ₀ : State K W_alg) (T : ℕ) :
    ‖(liftSearchProg U O T).eval x (embedParkedState init_in ψ₀) -
        embedParkedState init_in (run U ψ₀ f T)‖ ≤ (T : ℝ) * η * ‖ψ₀‖ := by
  induction T with
  | zero =>
    simp only [liftSearchProg, QueryProg.eval_ofUnitary, liftStateUnitary_embedParkedState,
      linearIsometryToEquiv_apply, run, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ T ih =>
    set ψ_app := (liftSearchProg U O T).eval x (embedParkedState init_in ψ₀)
    set ψ_id := run U ψ₀ f T
    have hstep_app :
        (liftSearchProg U O (T + 1)).eval x (embedParkedState init_in ψ₀) =
          liftStateUnitary (linearIsometryToEquiv (U (T + 1)))
            ((liftOracleProg O).eval x ψ_app) := by
      simp only [liftSearchProg, QueryProg.eval_comp, QueryProg.eval_ofUnitary,
        LinearIsometryEquiv.trans_apply, ψ_app]
    have hstep_id :
        embedParkedState (ι := ι) (V := V) init_in (run U ψ₀ f (T + 1)) =
          liftStateUnitary (linearIsometryToEquiv (U (T + 1)))
            (embedParkedState init_in (phaseOracle f ψ_id)) := by
      rw [liftStateUnitary_embedParkedState, linearIsometryToEquiv_apply]
      rfl
    rw [hstep_app, hstep_id, ← map_sub, LinearIsometryEquiv.norm_map]
    have htri :
        ‖(liftOracleProg O).eval x ψ_app - embedParkedState init_in (phaseOracle f ψ_id)‖ ≤
          ‖(liftOracleProg O).eval x ψ_app -
              (liftOracleProg O).eval x (embedParkedState init_in ψ_id)‖ +
            ‖(liftOracleProg O).eval x (embedParkedState init_in ψ_id) -
              embedParkedState init_in (phaseOracle f ψ_id)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hpart1 :
        ‖(liftOracleProg O).eval x ψ_app -
            (liftOracleProg O).eval x (embedParkedState init_in ψ_id)‖ =
          ‖ψ_app - embedParkedState init_in ψ_id‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hpart2 :
        ‖(liftOracleProg O).eval x (embedParkedState init_in ψ_id) -
            embedParkedState init_in (phaseOracle f ψ_id)‖ ≤ η * ‖ψ₀‖ := by
      have h := norm_liftOracleProg_sub_phaseOracle_le O x init_in f hη hO hO_diag ψ_id
      rwa [norm_run] at h
    calc
      ‖(liftOracleProg O).eval x ψ_app - embedParkedState init_in (phaseOracle f ψ_id)‖
        ≤ ‖ψ_app - embedParkedState init_in ψ_id‖ + η * ‖ψ₀‖ := by linarith
      _ ≤ (T : ℝ) * η * ‖ψ₀‖ + η * ‖ψ₀‖ := by linarith
      _ = ((T + 1 : ℕ) : ℝ) * η * ‖ψ₀‖ := by push_cast; ring

end HybridPerturbation

/-! ### `2^d`-Fold Amplified Grover `OR` Search via `Cslib.Quantum.twice` -/

section AmplifiedOrSearch

/-- Workspace type for `2^d` independent stages of `Cslib.Quantum.orStage K`. -/
@[expose] def IterTwiceWork : ℕ → ℕ → Type
  | 0, K => Unit × Fin (orRange K)
  | d + 1, K => IterTwiceWork d K × QueryBasis K (IterTwiceWork d K)

/-- Local `DecidableEq` instance for `Cslib.Quantum.QueryBasis`. -/
local instance instDecidableEqQueryBasis {K : ℕ} {W : Type*} [DecidableEq W] :
    DecidableEq (QueryBasis K W) :=
  Equiv.decidableEq QueryBasis.equiv

/-- `Fintype` instance for `IterTwiceWork d K`. -/
instance instFintypeIterTwiceWork : ∀ (d K : ℕ), Fintype (IterTwiceWork d K)
  | 0, K => inferInstanceAs (Fintype (Unit × Fin (orRange K)))
  | d + 1, K =>
    let _ := instFintypeIterTwiceWork d K
    inferInstanceAs (Fintype (IterTwiceWork d K × QueryBasis K (IterTwiceWork d K)))

/-- `DecidableEq` instance for `IterTwiceWork d K`. -/
instance instDecidableEqIterTwiceWork : ∀ (d K : ℕ), DecidableEq (IterTwiceWork d K)
  | 0, K => inferInstanceAs (DecidableEq (Unit × Fin (orRange K)))
  | d + 1, K =>
    let _ := instDecidableEqIterTwiceWork d K
    inferInstanceAs (DecidableEq (IterTwiceWork d K × QueryBasis K (IterTwiceWork d K)))

/-- `2^d`-fold amplified `OR_K` search algorithm obtained by iterating `Cslib.Quantum.twice` on
`Cslib.Quantum.orStage K`. -/
noncomputable def iterTwiceAlg : ∀ (d K : ℕ),
    ℕ → State K (IterTwiceWork d K) →ₗᵢ[ℂ] State K (IterTwiceWork d K)
  | 0, K => orStage K
  | d + 1, K => twice (2 ^ d * orRange K) (iterTwiceAlg d K)

/-- Unit initial state for `iterTwiceAlg d K`. -/
noncomputable def iterTwiceInit : ∀ (d K : ℕ), State K (IterTwiceWork d K)
  | 0, K => randomGroverInit K (orRange K)
  | d + 1, K => twiceInit (iterTwiceInit d K)

/-- Accepting basis outcomes for `iterTwiceAlg d K` (at least one of the `2^d` stages checked a
marked element). -/
def iterTwiceAccept : ∀ (d K : ℕ), Finset (Fin K × Bool × IterTwiceWork d K)
  | 0, _ => univ.filter fun x => x.2.1 = true
  | d + 1, K =>
    univ.filter fun x =>
      (x.1, x.2.1, x.2.2.1) ∈ iterTwiceAccept d K ∨
        QueryBasis.equiv x.2.2.2 ∈ iterTwiceAccept d K

/-- Canonical basepoint in `IterTwiceWork d K` (exists whenever `0 < K`). -/
def iterTwiceBase {K : ℕ} (hK : 0 < K) : ∀ d : ℕ, IterTwiceWork d K
  | 0 => ((), ⟨0, Nat.mul_pos (by decide) (Nat.succ_pos _)⟩)
  | d + 1 => (iterTwiceBase hK d, ⟨⟨0, hK⟩, false, iterTwiceBase hK d⟩)

theorem norm_iterTwiceInit (d : ℕ) {K : ℕ} (hK : 0 < K) : ‖iterTwiceInit d K‖ = 1 := by
  induction d with
  | zero =>
    exact norm_randomGroverInit hK (m := orRange K) (Nat.mul_pos (by decide) (Nat.succ_pos _))
  | succ d ih => exact norm_twiceInit ih

/-- Exact acceptance probability of `iterTwiceAlg d K`: `1 - (1 - p_stage(f)) ^ (2 ^ d)`. -/
theorem measureProb_run_iterTwice (d : ℕ) {K : ℕ} (hK : 0 < K) (f : Fin K → Bool) :
    measureProb (run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K))
        (iterTwiceAccept d K) =
      1 - (1 - ∑ i with f i = true,
        regProb (run (randomGrover K (orRange K)) (randomGroverInit K (orRange K)) f
          (orRange K - 1)) i) ^ (2 ^ d) := by
  classical
  induction d with
  | zero =>
    simp only [pow_zero, one_mul, pow_one, sub_sub_cancel, iterTwiceAlg, iterTwiceInit,
      iterTwiceAccept]
    have hset : (univ.filter fun x : Fin K × Bool × IterTwiceWork 0 K => x.2.1 = true) =
        univ.filter fun (_, b, _) => b = true := by
      ext ⟨i, b, w⟩; simp
    rw [hset]
    exact measureProb_run_orStage hK f
  | succ d ih =>
    have hT : 2 ^ (d + 1) * orRange K = 2 ^ d * orRange K + 2 ^ d * orRange K := by
      rw [pow_succ, mul_two, add_mul]
    rw [hT]
    have htw := measureProb_run_twice (T := 2 ^ d * orRange K) (U := iterTwiceAlg d K)
      (norm_iterTwiceInit d hK) f (iterTwiceAccept d K)
    have hlhs :
        measureProb (run (iterTwiceAlg (d + 1) K) (iterTwiceInit (d + 1) K) f
            (2 ^ d * orRange K + 2 ^ d * orRange K)) (iterTwiceAccept (d + 1) K) =
          measureProb (run (twice (2 ^ d * orRange K) (iterTwiceAlg d K))
            (twiceInit (iterTwiceInit d K)) f (2 ^ d * orRange K + 2 ^ d * orRange K))
            (univ.filter fun (i, b, w, q) =>
              (i, b, w) ∈ iterTwiceAccept d K ∨ QueryBasis.equiv q ∈ iterTwiceAccept d K) := by
      change measureProb (run (twice (2 ^ d * orRange K) (iterTwiceAlg d K))
          (twiceInit (iterTwiceInit d K)) f (2 ^ d * orRange K + 2 ^ d * orRange K))
          (iterTwiceAccept (d + 1) K) = _
      congr 1
    rw [hlhs, htw, ih]
    have hpow : ((1 - ∑ i with f i = true,
        regProb (run (randomGrover K (orRange K)) (randomGroverInit K (orRange K)) f
          (orRange K - 1)) i) ^ 2 ^ d) ^ 2 =
      (1 - ∑ i with f i = true,
        regProb (run (randomGrover K (orRange K)) (randomGroverInit K (orRange K)) f
          (orRange K - 1)) i) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ]
    linarith

/-- One-sided success probability guarantee of `iterTwiceAlg d K`:
* if `∃ k, f k = true`, acceptance probability is at least `1 - (9 / 16) ^ (2 ^ d)`;
* if `∀ k, f k = false`, acceptance probability is identically `0`. -/
theorem iterTwice_prob_bounds (d : ℕ) {K : ℕ} (hK : 0 < K) (f : Fin K → Bool) :
    ((∃ k : Fin K, f k = true) →
      1 - ((9 : ℝ) / 16) ^ (2 ^ d) ≤
        measureProb (run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K))
          (iterTwiceAccept d K)) ∧
    ((∀ k : Fin K, f k = false) →
      measureProb (run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K))
        (iterTwiceAccept d K) = 0) := by
  rw [measureProb_run_iterTwice d hK f]
  set p := ∑ i with f i = true,
    regProb (run (randomGrover K (orRange K)) (randomGroverInit K (orRange K)) f
      (orRange K - 1)) i
  have hp_le : p ≤ 1 := by
    have h := measureProb_le_measureProb_univ
      (run (orStage K) (randomGroverInit K (orRange K)) f (orRange K))
      (univ.filter fun (_, b, _) => b = true)
    rwa [measureProb_univ, norm_run,
      norm_randomGroverInit hK (m := orRange K) (Nat.mul_pos (by decide) (Nat.succ_pos _)),
      one_pow, measureProb_run_orStage hK] at h
  constructor
  · intro hf
    have hp7 : (7 : ℝ) / 16 ≤ p :=
      (by norm_num : (7 : ℝ) / 16 ≤ 1 / 2 - 1 / (4 * 4)).trans <|
        le_sum_regProb_run_randomGrover hK (m := orRange K) (by norm_num)
          (by
            have h' : (K : ℝ) ≤ ((Nat.sqrt K + 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast (Nat.lt_succ_sqrt' K).le
            calc (4 : ℝ) ^ 2 * K ≤ 4 ^ 2 * ((Nat.sqrt K + 1 : ℕ) : ℝ) ^ 2 := by gcongr
              _ = (orRange K : ℝ) ^ 2 := by simp only [orRange, Nat.cast_mul, Nat.cast_ofNat]; ring)
          f hf
    have h1 : (1 - p) ^ (2 ^ d) ≤ ((9 : ℝ) / 16) ^ (2 ^ d) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith
  · intro hf
    have hp0 : p = 0 := Finset.sum_eq_zero fun i hi => by
      have hfi := (Finset.mem_filter.mp hi).2
      rw [hf i] at hfi
      exact Bool.noConfusion hfi
    rw [hp0]
    norm_num

/-! ### Nested Grover `OR` Combinator (`groverOrProg`) -/

/-- Initial parked workspace state for `groverOrProg d hK O`. -/
@[expose] def groverOrInit {W_in : Type*} {K : ℕ} (hK : 0 < K) (d : ℕ) (init_in : W_in) :
    SearchWork W_in K (IterTwiceWork d K) :=
  ⟨init_in, (⟨0, hK⟩, false, iterTwiceBase hK d)⟩

/-- Full `QueryProg` implementing `2^d`-fold amplified Grover `OR` search over `Fin K` (`0 < K`)
using an approximate inner phase oracle `O : QueryProg ι V (W_in × (Fin K × Bool))`.
Starts from `|none, 0, groverOrInit hK d init_in⟩` using `prepKetUnitary` to prepare
`iterTwiceInit d K`. -/
noncomputable def groverOrProg {ι V W_in : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in]
    (d : ℕ) {K : ℕ} (hK : 0 < K) (O : QueryProg ι V (W_in × (Fin K × Bool))) :
    QueryProg ι V (SearchWork W_in K (IterTwiceWork d K)) :=
  let baseQ : Fin K × Bool × IterTwiceWork d K := (⟨0, hK⟩, false, iterTwiceBase hK d)
  let prep := QueryProg.ofUnitary
    (liftStateUnitary (prepKetUnitary baseQ (iterTwiceInit d K) (norm_iterTwiceInit d hK)))
  prep.comp (liftSearchProg (iterTwiceAlg d K) O (2 ^ d * orRange K))

@[simp]
theorem queries_groverOrProg {ι V W_in : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W_in]
    (d : ℕ) {K : ℕ} (hK : 0 < K) (O : QueryProg ι V (W_in × (Fin K × Bool))) :
    (groverOrProg d hK O).queries = 2 ^ d * orRange K * O.queries := by
  simp [groverOrProg]

/-- Acceptance predicate on the workspace of `groverOrProg d hK O`. -/
def groverOrAcc {W_in : Type*} (d K : ℕ) : SearchWork W_in K (IterTwiceWork d K) → Bool :=
  fun w => decide (w.state ∈ iterTwiceAccept d K)

/-- Ket-distance bound between `groverOrProg d hK O` and the ideal `iterTwiceAlg d K` final state
embedded in the clean parked subspace. -/
theorem groverOrProg_norm_sub_ideal {ι V W_in : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W_in] [DecidableEq W_in]
    (d : ℕ) {K : ℕ} (hK : 0 < K) (O : QueryProg ι V (W_in × (Fin K × Bool)))
    (x : ι → V) (init_in : W_in) (f : Fin K → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hO : ∀ (k : Fin K) (b : Bool),
      ‖O.eval x (ket (none, 0, (init_in, (k, b)))) -
          (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init_in, (k, b)))‖ ≤ η)
    (hO_diag : ∀ (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w_in : W_in)
      (k' : Fin K) (b' : Bool), (k', b') ≠ (k, b) →
      (O.eval x (ket (none, 0, (init_in, (k, b))))).ofLp (idx, v, (w_in, (k', b'))) = 0) :
    ‖(groverOrProg d hK O).eval x (ket (none, 0, groverOrInit hK d init_in)) -
        embedParkedState init_in
          (run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K))‖ ≤
      ((2 ^ d * orRange K : ℕ) : ℝ) * η := by
  have hact_eq :
      (groverOrProg d hK O).eval x (ket (none, 0, groverOrInit hK d init_in)) =
        (liftSearchProg (iterTwiceAlg d K) O (2 ^ d * orRange K)).eval x
          (embedParkedState init_in (iterTwiceInit d K)) := by
    simp only [groverOrProg, groverOrInit, QueryProg.eval_comp, QueryProg.eval_ofUnitary,
      LinearIsometryEquiv.trans_apply]
    rw [← embedParkedState_ket, liftStateUnitary_embedParkedState, prepKetUnitary_ket]
  rw [hact_eq]
  have h := norm_liftSearchProg_sub_ideal_le (iterTwiceAlg d K) O x init_in f hη hO hO_diag
    (iterTwiceInit d K) (2 ^ d * orRange K)
  rwa [norm_iterTwiceInit d hK, mul_one] at h

/-- **Nested Grover `OR` Amplitude Error Bound**: if `O` is an `η`-approximate diagonal phase
oracle for `f : Fin K → Bool`, then `groverOrProg d hK O` computes `decide (∃ k, f k = true)`
from parked clean basis state `groverOrInit hK d init_in` with wrong-output amplitude norm at most
`(3 / 4) ^ (2 ^ d) + (2 ^ d * orRange K : ℝ) * η`. -/
theorem groverOrProg_computesAmp {ι V W_in : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W_in] [DecidableEq W_in]
    (d : ℕ) {K : ℕ} (hK : 0 < K) (O : QueryProg ι V (W_in × (Fin K × Bool)))
    (x : ι → V) (init_in : W_in) (f : Fin K → Bool) {η : ℝ} (hη : 0 ≤ η)
    (hO : ∀ (k : Fin K) (b : Bool),
      ‖O.eval x (ket (none, 0, (init_in, (k, b)))) -
          (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init_in, (k, b)))‖ ≤ η)
    (hO_diag : ∀ (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w_in : W_in)
      (k' : Fin K) (b' : Bool), (k', b') ≠ (k, b) →
      (O.eval x (ket (none, 0, (init_in, (k, b))))).ofLp (idx, v, (w_in, (k', b'))) = 0) :
    ComputesAmp (groverOrProg d hK O) x (groverOrInit hK d init_in)
      (groverOrAcc d K) (decide (∃ k : Fin K, f k = true))
      (((3 : ℝ) / 4) ^ (2 ^ d) + ((2 ^ d * orRange K : ℕ) : ℝ) * η) := by
  apply ComputesAmp.of_norm_wrongProj_le
  set targetVal : Bool := decide (∃ k : Fin K, f k = true)
  set ψ_act := (groverOrProg d hK O).eval x (ket (none, 0, groverOrInit hK d init_in))
  set φ_id := run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K)
  set ψ_id := embedParkedState (ι := ι) (V := V) init_in φ_id
  have hhyb : ‖ψ_act - ψ_id‖ ≤ ((2 ^ d * orRange K : ℕ) : ℝ) * η :=
    groverOrProg_norm_sub_ideal d hK O x init_in f hη hO hO_diag
  have hlin : wrongProj (groverOrAcc d K) targetVal ψ_act =
      wrongProj (groverOrAcc d K) targetVal ψ_id +
        wrongProj (groverOrAcc d K) targetVal (ψ_act - ψ_id) := by
    ext p
    rw [WithLp.ofLp_add, Pi.add_apply, wrongProj_apply, wrongProj_apply, wrongProj_apply,
      WithLp.ofLp_sub, Pi.sub_apply]
    by_cases hp : groverOrAcc d K p.2.2 ≠ targetVal
    · simp [hp]
    · simp [hp]
  have htri : ‖wrongProj (groverOrAcc d K) targetVal ψ_act‖ ≤
      ‖wrongProj (groverOrAcc d K) targetVal ψ_id‖ + ‖ψ_act - ψ_id‖ := by
    rw [hlin]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_wrongProj_le _ _ _))
  have hid_err : ‖wrongProj (groverOrAcc d K) targetVal ψ_id‖ ≤ ((3 : ℝ) / 4) ^ (2 ^ d) := by
    have hsq_eq :
        ‖wrongProj (groverOrAcc d K) targetVal ψ_id‖ ^ 2 =
          measureProb φ_id (univ.filter fun q => decide (q ∈ iterTwiceAccept d K) ≠ targetVal) := by
      rw [norm_sq_wrongProj, measureProb, measureProb, Finset.sum_filter, Finset.sum_filter]
      have hsplit :
          ∑ p : Option ι × V × SearchWork W_in K (IterTwiceWork d K),
              (if groverOrAcc d K p.2.2 ≠ targetVal then ‖ψ_id.ofLp p‖ ^ 2 else 0) =
            ∑ q : Fin K × Bool × IterTwiceWork d K, ∑ s : Option ι × V × W_in,
              (if groverOrAcc d K ⟨s.2.2, q⟩ ≠ targetVal then
                ‖ψ_id.ofLp (s.1, s.2.1, ⟨s.2.2, q⟩)‖ ^ 2 else 0) :=
        (Fintype.sum_equiv searchStateEquiv _
          (fun p =>
            if groverOrAcc d K ⟨p.2.2.2, p.1⟩ ≠ targetVal then
              ‖ψ_id.ofLp (p.2.1, p.2.2.1, ⟨p.2.2.2, p.1⟩)‖ ^ 2
            else 0)
          fun ⟨_, _, ⟨_, _⟩⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hsplit]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single (none, 0, init_in)]
      · simp [ψ_id, embedParkedState_apply, groverOrAcc]
      · intro s _ hs
        have hnot : ¬ (s.1 = none ∧ s.2.1 = 0 ∧ s.2.2 = init_in) := by
          rintro ⟨h1, h2, h3⟩; apply hs
          rcases s with ⟨s1, s2, s3⟩; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl
        simp [ψ_id, embedParkedState_apply, hnot]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsq_le : ‖wrongProj (groverOrAcc d K) targetVal ψ_id‖ ^ 2 ≤
        (((3 : ℝ) / 4) ^ (2 ^ d)) ^ 2 := by
      rw [hsq_eq, ← pow_mul, mul_comm (2 ^ d) 2, pow_mul,
        show ((3 : ℝ) / 4) ^ 2 = 9 / 16 by norm_num]
      have hbounds := iterTwice_prob_bounds d hK f
      by_cases hf : ∃ k : Fin K, f k = true
      · have hcompl :
            (univ.filter fun q : Fin K × Bool × IterTwiceWork d K =>
              decide (q ∈ iterTwiceAccept d K) ≠ targetVal) = (iterTwiceAccept d K)ᶜ := by
          ext q; simp [targetVal, hf]
        rw [hcompl, measureProb_compl, norm_run, norm_iterTwiceInit d hK, one_pow]
        linarith [hbounds.1 hf]
      · have hall : ∀ k : Fin K, f k = false := fun k => by
          cases hfk : f k with
          | false => rfl
          | true => exact absurd ⟨k, hfk⟩ hf
        have hset :
            (univ.filter fun q : Fin K × Bool × IterTwiceWork d K =>
              decide (q ∈ iterTwiceAccept d K) ≠ targetVal) = iterTwiceAccept d K := by
          ext q; simp [targetVal, hf]
        rw [hset, hbounds.2 hall]
        positivity
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  linarith

/-! ### Multiplexed Clean Phase Oracle (`muxCtrlPhaseProg`) -/

private def muxPhaseEquiv {W : Type*} {K : ℕ} :
    (W × Bool) × Fin K ≃ W × (Fin K × Bool) where
  toFun := fun ((w, b), k) => (w, (k, b))
  invFun := fun (w, (k, b)) => ((w, b), k)
  left_inv := fun ((_, _), _) => rfl
  right_inv := fun (_, (_, _)) => rfl

/-- Multiplex a family `P : Fin K → QueryProg ι V W` (with uniform query count `T`) of cleanly
uncomputed controlled phase oracles into a single phase oracle on `W × (Fin K × Bool)` using
`2 * T` QRAM queries. -/
noncomputable def muxCtrlPhaseProg {ι V W : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (T : ℕ) (P : Fin K → QueryProg ι V W) (hT : ∀ k, (P k).queries = T) (acc : W → Bool) :
    QueryProg ι V (W × (Fin K × Bool)) :=
  (QueryProg.mux (2 * T) (fun k => ctrlCleanPhaseProg (P k) acc)
    (fun k => by simp [hT k])).relabel muxPhaseEquiv

@[simp]
theorem queries_muxCtrlPhaseProg {ι V W : Type*} {K : ℕ}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W]
    (T : ℕ) (P : Fin K → QueryProg ι V W) (hT : ∀ k, (P k).queries = T) (acc : W → Bool) :
    (muxCtrlPhaseProg T P hT acc).queries = 2 * T := by
  simp [muxCtrlPhaseProg]

theorem norm_muxCtrlPhaseProg_sub_le {ι V W : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (T : ℕ) (P : Fin K → QueryProg ι V W) (hT : ∀ k, (P k).queries = T) (acc : W → Bool)
    (x : ι → V) (init : W) (f : Fin K → Bool) {ε : ℝ}
    (hP : ∀ k : Fin K, ComputesAmp (P k) x init acc (f k) ε) (k : Fin K) (b : Bool) :
    ‖(muxCtrlPhaseProg T P hT acc).eval x (ket (none, 0, (init, (k, b)))) -
        (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init, (k, b)))‖ ≤ 2 * ε := by
  have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) muxPhaseEquiv).symm
      (ket ((none : Option ι), (0 : V), (init, (k, b)))) =
      QueryProg.embedSliceG k (ket ((none : Option ι), (0 : V), (init, b))) := by
    rw [QueryProg.embedSliceG_ket]
    apply (QueryProg.relabelUnitary muxPhaseEquiv).injective
    rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
    rfl
  have h2 : ket ((none : Option ι), (0 : V), (init, (k, b))) =
      QueryProg.relabelUnitary muxPhaseEquiv
        (QueryProg.embedSliceG k (ket ((none : Option ι), (0 : V), (init, b)))) := by
    rw [QueryProg.embedSliceG_ket, QueryProg.relabelUnitary_ket]
    rfl
  simp only [muxCtrlPhaseProg, QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply, h1,
    QueryProg.eval_mux_embedSliceG]
  rw [h2, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  have hsub :
      QueryProg.embedSliceG k ((ctrlCleanPhaseProg (P k) acc).eval x (ket (none, 0, (init, b)))) -
          (if b && f k then (-1 : ℂ) else 1) •
            QueryProg.embedSliceG k (ket ((none : Option ι), (0 : V), (init, b))) =
        QueryProg.embedSliceG k
          ((ctrlCleanPhaseProg (P k) acc).eval x (ket (none, 0, (init, b))) -
            (if b && f k then (-1 : ℂ) else 1) • ket (none, 0, (init, b))) := by
    ext ⟨idx, v, wb, k'⟩
    by_cases hk : k' = k
    · subst hk; cases b <;> cases f k' <;> simp [QueryProg.embedSliceG_apply]
    · cases b <;> cases f k <;> simp [QueryProg.embedSliceG_apply, hk]
  rw [hsub, QueryProg.norm_embedSliceG]
  exact norm_ctrlCleanPhaseProg_sub_le (hP k) b

theorem muxCtrlPhaseProg_diag {ι V W : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (T : ℕ) (P : Fin K → QueryProg ι V W) (hT : ∀ k, (P k).queries = T) (acc : W → Bool)
    (x : ι → V) (init : W) (k : Fin K) (b : Bool) (idx : Option ι) (v : V) (w : W)
    (k' : Fin K) (b' : Bool) (hne : (k', b') ≠ (k, b)) :
    ((muxCtrlPhaseProg T P hT acc).eval x (ket (none, 0, (init, (k, b))))).ofLp
      (idx, v, (w, (k', b'))) = 0 := by
  have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) muxPhaseEquiv).symm
      (ket ((none : Option ι), (0 : V), (init, (k, b)))) =
      QueryProg.embedSliceG k (ket ((none : Option ι), (0 : V), (init, b))) := by
    rw [QueryProg.embedSliceG_ket]
    apply (QueryProg.relabelUnitary muxPhaseEquiv).injective
    rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
    rfl
  rw [muxCtrlPhaseProg, QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, h1, QueryProg.eval_mux_embedSliceG,
    QueryProg.relabelUnitary_apply]
  change (QueryProg.embedSliceG k
    ((ctrlCleanPhaseProg (P k) acc).eval x (ket (none, 0, (init, b))))).ofLp
      (idx, v, ((w, b'), k')) = 0
  rw [QueryProg.embedSliceG_apply]
  by_cases hk : k' = k
  · subst hk
    have hb : b' ≠ b := fun h => hne (by subst h; rfl)
    simp [ctrlCleanPhaseProg_diag (P k') acc x init b idx v w b' hb]
  · simp [hk]

/-- Direct ket-distance bound for `groverOrProg` composed with `muxCtrlPhaseProg`. -/
theorem groverOrProg_muxCtrlPhase_norm_sub_ideal {ι V W : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (d : ℕ) (hK : 0 < K) (T : ℕ) (P : Fin K → QueryProg ι V W)
    (hT : ∀ k, (P k).queries = T) (acc : W → Bool)
    (x : ι → V) (init : W) (f : Fin K → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ k : Fin K, ComputesAmp (P k) x init acc (f k) ε) :
    ‖(groverOrProg d hK (muxCtrlPhaseProg T P hT acc)).eval x
          (ket (none, 0, groverOrInit hK d init)) -
        embedParkedState init
          (run (iterTwiceAlg d K) (iterTwiceInit d K) f (2 ^ d * orRange K))‖ ≤
      ((2 ^ d * orRange K : ℕ) : ℝ) * (2 * ε) :=
  groverOrProg_norm_sub_ideal d hK (muxCtrlPhaseProg T P hT acc) x init f (by linarith)
    (norm_muxCtrlPhaseProg_sub_le T P hT acc x init f hP)
    (muxCtrlPhaseProg_diag T P hT acc x init)

/-- Direct amplitude-error bound for `groverOrProg` composed with `muxCtrlPhaseProg`. -/
theorem groverOrProg_muxCtrlPhase_computesAmp {ι V W : Type*} {K : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W] [DecidableEq W]
    (d : ℕ) (hK : 0 < K) (T : ℕ) (P : Fin K → QueryProg ι V W)
    (hT : ∀ k, (P k).queries = T) (acc : W → Bool)
    (x : ι → V) (init : W) (f : Fin K → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ k : Fin K, ComputesAmp (P k) x init acc (f k) ε) :
    ComputesAmp (groverOrProg d hK (muxCtrlPhaseProg T P hT acc)) x
      (groverOrInit hK d init)
      (groverOrAcc d K) (decide (∃ k : Fin K, f k = true))
      (((3 : ℝ) / 4) ^ (2 ^ d) + ((2 ^ d * orRange K : ℕ) : ℝ) * (2 * ε)) :=
  groverOrProg_computesAmp d hK (muxCtrlPhaseProg T P hT acc) x init f (by linarith)
    (norm_muxCtrlPhaseProg_sub_le T P hT acc x init f hP)
    (muxCtrlPhaseProg_diag T P hT acc x init)

end AmplifiedOrSearch

/-! ### Sequential OR Combination of Two Independent Quantum Decision Programs -/

section OrCombine

private def swapWork {W₁ W₂ : Type*} : W₂ × W₁ ≃ W₁ × W₂ := Equiv.prodComm W₂ W₁

/-- Run `P₁` on `W₁` (framed over `W₂`), then `P₂` on `W₂` (framed over `W₁`), using
`P₁.queries + P₂.queries` QRAM queries. -/
noncomputable def orCombineProg {ι V W₁ W₂ : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W₁] [Fintype W₂]
    (P₁ : QueryProg ι V W₁) (P₂ : QueryProg ι V W₂) :
    QueryProg ι V (W₁ × W₂) :=
  (P₁.frame W₂).comp ((P₂.frame W₁).relabel swapWork)

@[simp]
theorem queries_orCombineProg {ι V W₁ W₂ : Type*}
    [Fintype ι] [Fintype V] [AddCommGroup V] [Fintype W₁] [Fintype W₂]
    (P₁ : QueryProg ι V W₁) (P₂ : QueryProg ι V W₂) :
    (orCombineProg P₁ P₂).queries = P₁.queries + P₂.queries := by
  simp [orCombineProg]

/-- Acceptance set of `orCombineProg`: accept iff either `acc₁ w₁ = true` or `acc₂ w₂ = true`. -/
def orCombineAccept {ι V W₁ W₂ : Type*}
    [Fintype ι] [Fintype V] [Fintype W₁] [Fintype W₂]
    (acc₁ : W₁ → Bool) (acc₂ : W₂ → Bool) :
    Finset (Option ι × V × (W₁ × W₂)) :=
  univ.filter fun p => acc₁ p.2.2.1 = true ∨ acc₂ p.2.2.2 = true

/-- **OR-combination error guarantee**: suppose `P₁` approximates an ideal parked state `φ₁`
(norm `1`, on `W₁`) within distance `η₁` and `P₂` approximates an ideal parked state `φ₂`
(norm `1`, on `W₂`) within distance `η₂`. Then `orCombineProg P₁ P₂` accepts with probability
within `2 * (η₁ + η₂)` of `1 - (1 - p₁) * (1 - p₂)`, where `p₁`, `p₂` are the ideal acceptance
probabilities of `φ₁`, `φ₂`. -/
theorem abs_measureProb_orCombine_sub_le {ι V W₁ W₂ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (P₁ : QueryProg ι V W₁) (P₂ : QueryProg ι V W₂) (x : ι → V)
    (init₁ : W₁) (init₂ : W₂) (acc₁ : W₁ → Bool) (acc₂ : W₂ → Bool)
    (φ₁ : EuclideanSpace ℂ W₁) (φ₂ : EuclideanSpace ℂ W₂)
    (hφ₁ : ‖φ₁‖ = 1) (hφ₂ : ‖φ₂‖ = 1) {η₁ η₂ : ℝ}
    (h₁ : ‖P₁.eval x (ket (none, 0, init₁)) -
        WithLp.toLp 2 (fun (p : Option ι × V × W₁) =>
          if p.1 = none ∧ p.2.1 = 0 then φ₁.ofLp p.2.2 else 0)‖ ≤ η₁)
    (h₂ : ‖P₂.eval x (ket (none, 0, init₂)) -
        WithLp.toLp 2 (fun (p : Option ι × V × W₂) =>
          if p.1 = none ∧ p.2.1 = 0 then φ₂.ofLp p.2.2 else 0)‖ ≤ η₂) :
    |measureProb ((orCombineProg P₁ P₂).eval x (ket (none, 0, (init₁, init₂))))
        (orCombineAccept acc₁ acc₂) -
      (1 - (1 - measureProb φ₁ (univ.filter fun w₁ => acc₁ w₁ = true)) *
        (1 - measureProb φ₂ (univ.filter fun w₂ => acc₂ w₂ = true)))| ≤
      2 * (η₁ + η₂) := by
  let emb₁ : ValueState (Option ι) V W₁ :=
    WithLp.toLp 2 fun p => if p.1 = none ∧ p.2.1 = 0 then φ₁.ofLp p.2.2 else 0
  let emb₂ : ValueState (Option ι) V W₂ :=
    WithLp.toLp 2 fun p => if p.1 = none ∧ p.2.1 = 0 then φ₂.ofLp p.2.2 else 0
  let embProd : ValueState (Option ι) V (W₁ × W₂) :=
    WithLp.toLp 2 fun p =>
      if p.1 = none ∧ p.2.1 = 0 then φ₁.ofLp p.2.2.1 * φ₂.ofLp p.2.2.2 else 0
  set Q₂ := ((P₂.frame W₁).relabel swapWork).eval x
  have hstep1 :
      (P₁.frame W₂).eval x (ket (none, 0, (init₁, init₂))) =
        QueryProg.embedSliceG init₂ (P₁.eval x (ket (none, 0, init₁))) := by
    rw [← QueryProg.embedSliceG_ket, QueryProg.eval_frame_embedSliceG]
  have hdist1 :
      ‖Q₂ ((P₁.frame W₂).eval x (ket (none, 0, (init₁, init₂)))) -
          Q₂ (QueryProg.embedSliceG init₂ emb₁)‖ ≤ η₁ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, hstep1]
    have hsub : QueryProg.embedSliceG init₂ (P₁.eval x (ket (none, 0, init₁))) -
        QueryProg.embedSliceG init₂ emb₁ =
          QueryProg.embedSliceG init₂ (P₁.eval x (ket (none, 0, init₁)) - emb₁) := by
      ext ⟨i, v, w₁, w₂⟩; by_cases hw : w₂ = init₂ <;> simp [QueryProg.embedSliceG_apply, hw]
    rw [hsub, QueryProg.norm_embedSliceG]
    exact h₁
  have hmid_decomp :
      QueryProg.embedSliceG init₂ emb₁ =
        ∑ w₁ : W₁, φ₁.ofLp w₁ • ket ((none : Option ι), (0 : V), (w₁, init₂)) := by
    ext ⟨i, v, w₁, w₂⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, QueryProg.embedSliceG_apply, emb₁]
    by_cases h : i = none ∧ v = 0 ∧ w₂ = init₂
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.sum_eq_single w₁]
      · simp
      · intro w₁' _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · symm
      have hlhs : (if w₂ = init₂ then if i = none ∧ v = 0 then φ₁.ofLp w₁ else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; exact h ⟨h2.1, h2.2, h1⟩
        · rfl
        · rfl
      rw [hlhs]
      refine Finset.sum_eq_zero fun w₁' _ => ?_
      have hne : (i, v, w₁, w₂) ≠ (none, 0, w₁', init₂) := by
        intro heq; apply h
        exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq,
          congrArg (fun p => p.2.2.2) heq⟩
      simp [hne]
  have hQ2_ket : ∀ w₁ : W₁,
      Q₂ (ket ((none : Option ι), (0 : V), (w₁, init₂))) =
        QueryProg.relabelUnitary swapWork
          (QueryProg.embedSliceG w₁ (P₂.eval x (ket ((none : Option ι), (0 : V), init₂)))) := by
    intro w₁
    simp only [Q₂, QueryProg.eval_relabel, LinearIsometryEquiv.trans_apply]
    have h1 : (QueryProg.relabelUnitary (ι := ι) (V := V) swapWork).symm
        (ket ((none : Option ι), (0 : V), (w₁, init₂))) =
        QueryProg.embedSliceG w₁ (ket ((none : Option ι), (0 : V), init₂)) := by
      rw [QueryProg.embedSliceG_ket]
      apply (QueryProg.relabelUnitary swapWork).injective
      rw [LinearIsometryEquiv.apply_symm_apply, QueryProg.relabelUnitary_ket]
      rfl
    rw [h1, QueryProg.eval_frame_embedSliceG]
  have hQ2_coord : ∀ (i : Option ι) (v : V) (w₁ : W₁) (w₂ : W₂),
      (Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd).ofLp (i, v, (w₁, w₂)) =
        φ₁.ofLp w₁ * (P₂.eval x (ket (none, 0, init₂)) - emb₂).ofLp (i, v, w₂) := by
    intro i v w₁ w₂
    rw [WithLp.ofLp_sub, Pi.sub_apply, hmid_decomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have hsum :
        ∑ w₁' : W₁,
            (Q₂ (φ₁.ofLp w₁' • ket ((none : Option ι), (0 : V), (w₁', init₂)))).ofLp
              (i, v, (w₁, w₂)) =
          φ₁.ofLp w₁ * (P₂.eval x (ket (none, 0, init₂))).ofLp (i, v, w₂) := by
      rw [Finset.sum_eq_single w₁]
      · rw [map_smul, PiLp.smul_apply, smul_eq_mul, hQ2_ket]
        simp [QueryProg.relabelUnitary_apply, swapWork, QueryProg.embedSliceG_apply]
      · intro w₁' _ hne
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, hQ2_ket]
        simp [QueryProg.relabelUnitary_apply, swapWork, QueryProg.embedSliceG_apply, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    by_cases h : i = none ∧ v = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [embProd, emb₂]
      ring
    · simp [embProd, emb₂, h]
  have hdist2 : ‖Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd‖ ≤ η₂ := by
    have hη₂ : 0 ≤ η₂ := (norm_nonneg _).trans h₂
    have hsq : ‖Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd‖ ^ 2 ≤ η₂ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      let e : (Option ι × V × (W₁ × W₂)) ≃ W₁ × (Option ι × V × W₂) :=
        { toFun := fun (i, v, (w₁, w₂)) => (w₁, (i, v, w₂))
          invFun := fun (w₁, (i, v, w₂)) => (i, v, (w₁, w₂))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsplit :
          ∑ p : Option ι × V × (W₁ × W₂),
              ‖(Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd).ofLp p‖ ^ 2 =
            ∑ w₁ : W₁, ∑ s : Option ι × V × W₂,
              ‖(Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd).ofLp
                (s.1, s.2.1, (w₁, s.2.2))‖ ^ 2 :=
        (Fintype.sum_equiv e _
          (fun q =>
            ‖(Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd).ofLp
              (q.2.1, q.2.2.1, (q.1, q.2.2.2))‖ ^ 2)
          fun ⟨_, _, ⟨_, _⟩⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hsplit]
      have hterm : ∀ w₁ : W₁,
          ∑ s : Option ι × V × W₂,
            ‖(Q₂ (QueryProg.embedSliceG init₂ emb₁) - embProd).ofLp (s.1, s.2.1, (w₁, s.2.2))‖ ^ 2 =
            ‖φ₁.ofLp w₁‖ ^ 2 * ‖P₂.eval x (ket (none, 0, init₂)) - emb₂‖ ^ 2 := by
        intro w₁
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨i, v, w₂⟩ _ => ?_
        rw [hQ2_coord i v w₁ w₂, norm_mul, mul_pow]
      simp_rw [hterm, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hφ₁, one_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    exact (sq_le_sq₀ (norm_nonneg _) hη₂).mp hsq
  have hdist_total :
      ‖(orCombineProg P₁ P₂).eval x (ket (none, 0, (init₁, init₂))) - embProd‖ ≤ η₁ + η₂ := by
    rw [orCombineProg, QueryProg.eval_comp, LinearIsometryEquiv.trans_apply]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Q₂ (QueryProg.embedSliceG init₂ emb₁)) _).trans
      (add_le_add hdist1 hdist2)
  have hnorm_act : ‖(orCombineProg P₁ P₂).eval x (ket (none, 0, (init₁, init₂)))‖ = 1 := by
    simp [norm_ket]
  have hnorm_emb : ‖embProd‖ = 1 := by
    have hsq : ‖embProd‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      let e : (Option ι × V × (W₁ × W₂)) ≃ (W₁ × W₂) × (Option ι × V) :=
        { toFun := fun (i, v, w) => (w, (i, v))
          invFun := fun (w, (i, v)) => (i, v, w)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsplit :
          ∑ p : Option ι × V × (W₁ × W₂), ‖embProd.ofLp p‖ ^ 2 =
            ∑ w : W₁ × W₂, ∑ s : Option ι × V, ‖embProd.ofLp (s.1, s.2, w)‖ ^ 2 :=
        (Fintype.sum_equiv e _ (fun q => ‖embProd.ofLp (q.2.1, q.2.2, q.1)‖ ^ 2)
          fun ⟨_, _, _⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hsplit]
      have hsingle : ∀ w : W₁ × W₂,
          ∑ s : Option ι × V, ‖embProd.ofLp (s.1, s.2, w)‖ ^ 2 =
            ‖φ₁.ofLp w.1‖ ^ 2 * ‖φ₂.ofLp w.2‖ ^ 2 := by
        intro w
        rw [Finset.sum_eq_single (none, 0)]
        · simp [embProd, mul_pow]
        · intro s _ hs
          have hnot : ¬ (s.1 = none ∧ s.2 = 0) := by
            rintro ⟨h1, h2⟩; apply hs; rcases s with ⟨s1, s2⟩
            simp only at h1 h2; subst h1; subst h2; rfl
          simp [embProd, hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hsingle]
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
        hφ₁, hφ₂]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hprob_emb :
      measureProb embProd (orCombineAccept acc₁ acc₂) =
        1 - (1 - measureProb φ₁ (univ.filter fun w₁ => acc₁ w₁ = true)) *
          (1 - measureProb φ₂ (univ.filter fun w₂ => acc₂ w₂ = true)) := by
    have hcompl :
        measureProb embProd (orCombineAccept acc₁ acc₂)ᶜ =
          (1 - measureProb φ₁ (univ.filter fun w₁ => acc₁ w₁ = true)) *
            (1 - measureProb φ₂ (univ.filter fun w₂ => acc₂ w₂ = true)) := by
      have hc₁ : 1 - measureProb φ₁ (univ.filter fun w₁ => acc₁ w₁ = true) =
          measureProb φ₁ (univ.filter fun w₁ => acc₁ w₁ = false) := by
        have h := measureProb_compl φ₁ (univ.filter fun w₁ => acc₁ w₁ = true)
        rw [hφ₁, one_pow] at h
        rw [← h]
        congr 1; ext w₁; cases acc₁ w₁ <;> simp
      have hc₂ : 1 - measureProb φ₂ (univ.filter fun w₂ => acc₂ w₂ = true) =
          measureProb φ₂ (univ.filter fun w₂ => acc₂ w₂ = false) := by
        have h := measureProb_compl φ₂ (univ.filter fun w₂ => acc₂ w₂ = true)
        rw [hφ₂, one_pow] at h
        rw [← h]
        congr 1; ext w₂; cases acc₂ w₂ <;> simp
      rw [hc₁, hc₂, measureProb, measureProb, measureProb, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_mul_sum]
      let e : (Option ι × V × (W₁ × W₂)) ≃ (W₁ × W₂) × (Option ι × V) :=
        { toFun := fun (i, v, w) => (w, (i, v))
          invFun := fun (w, (i, v)) => (i, v, w)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hset : (orCombineAccept acc₁ acc₂)ᶜ =
          univ.filter fun p : Option ι × V × (W₁ × W₂) =>
            acc₁ p.2.2.1 = false ∧ acc₂ p.2.2.2 = false := by
        ext ⟨i, v, w₁, w₂⟩
        cases acc₁ w₁ <;> cases acc₂ w₂ <;> simp [orCombineAccept]
      rw [hset, Finset.sum_filter]
      have hsplit :
          ∑ p : Option ι × V × (W₁ × W₂),
              (if acc₁ p.2.2.1 = false ∧ acc₂ p.2.2.2 = false then ‖embProd.ofLp p‖ ^ 2 else 0) =
            ∑ w₁ : W₁, ∑ w₂ : W₂, ∑ s : Option ι × V,
              (if acc₁ w₁ = false ∧ acc₂ w₂ = false then
                ‖embProd.ofLp (s.1, s.2, (w₁, w₂))‖ ^ 2 else 0) :=
        (Fintype.sum_equiv e _
          (fun q =>
            if acc₁ q.1.1 = false ∧ acc₂ q.1.2 = false then
              ‖embProd.ofLp (q.2.1, q.2.2, q.1)‖ ^ 2
            else 0)
          fun ⟨_, _, _⟩ => rfl).trans
          ((Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _))
      rw [hsplit]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      rw [Finset.sum_eq_single (none, 0)]
      · cases acc₁ w₁ <;> cases acc₂ w₂ <;> simp [embProd, mul_pow]
      · intro s _ hs
        have hnot : ¬ (s.1 = none ∧ s.2 = 0) := by
          rintro ⟨h1, h2⟩; apply hs; rcases s with ⟨s1, s2⟩
          simp only at h1 h2; subst h1; subst h2; rfl
        simp [embProd, hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmc := measureProb_compl embProd (orCombineAccept acc₁ acc₂)
    rw [hnorm_emb, one_pow] at hmc
    linarith
  rw [← hprob_emb]
  exact (abs_measureProb_sub_le hnorm_act hnorm_emb (orCombineAccept acc₁ acc₂)).trans
    (mul_le_mul_of_nonneg_left hdist_total (by norm_num))

/-- Specialization of `abs_measureProb_orCombine_sub_le` to combining two `groverOrProg` searches
with ideal states `φ₁`, `φ₂` embedded via `embedParkedState`. -/
theorem abs_measureProb_orCombine_grover_sub_le {ι V W₁ W₂ : Type*} {d₁ d₂ K₁ K₂ : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (O₁ : QueryProg ι V (W₁ × (Fin K₁ × Bool)))
    (O₂ : QueryProg ι V (W₂ × (Fin K₂ × Bool)))
    (x : ι → V) (init₁ : W₁) (init₂ : W₂) (f₁ : Fin K₁ → Bool) (f₂ : Fin K₂ → Bool)
    {η₁ η₂ : ℝ}
    (h₁ : ‖(groverOrProg d₁ hK₁ O₁).eval x (ket (none, 0, groverOrInit hK₁ d₁ init₁)) -
          embedParkedState init₁
            (run (iterTwiceAlg d₁ K₁) (iterTwiceInit d₁ K₁) f₁ (2 ^ d₁ * orRange K₁))‖ ≤ η₁)
    (h₂ : ‖(groverOrProg d₂ hK₂ O₂).eval x (ket (none, 0, groverOrInit hK₂ d₂ init₂)) -
          embedParkedState init₂
            (run (iterTwiceAlg d₂ K₂) (iterTwiceInit d₂ K₂) f₂ (2 ^ d₂ * orRange K₂))‖ ≤ η₂) :
    |measureProb
        ((orCombineProg (groverOrProg d₁ hK₁ O₁) (groverOrProg d₂ hK₂ O₂)).eval x
          (ket (none, 0, (groverOrInit hK₁ d₁ init₁, groverOrInit hK₂ d₂ init₂))))
        (orCombineAccept (groverOrAcc d₁ K₁) (groverOrAcc d₂ K₂)) -
      (1 - (1 - measureProb (run (iterTwiceAlg d₁ K₁) (iterTwiceInit d₁ K₁) f₁
              (2 ^ d₁ * orRange K₁)) (iterTwiceAccept d₁ K₁)) *
        (1 - measureProb (run (iterTwiceAlg d₂ K₂) (iterTwiceInit d₂ K₂) f₂
              (2 ^ d₂ * orRange K₂)) (iterTwiceAccept d₂ K₂)))| ≤
      2 * (η₁ + η₂) := by
  set φ₁ := run (iterTwiceAlg d₁ K₁) (iterTwiceInit d₁ K₁) f₁ (2 ^ d₁ * orRange K₁)
  set φ₂ := run (iterTwiceAlg d₂ K₂) (iterTwiceInit d₂ K₂) f₂ (2 ^ d₂ * orRange K₂)
  let ψ₁ : EuclideanSpace ℂ (SearchWork W₁ K₁ (IterTwiceWork d₁ K₁)) :=
    WithLp.toLp 2 fun w => if w.inner = init₁ then φ₁.ofLp w.state else 0
  let ψ₂ : EuclideanSpace ℂ (SearchWork W₂ K₂ (IterTwiceWork d₂ K₂)) :=
    WithLp.toLp 2 fun w => if w.inner = init₂ then φ₂.ofLp w.state else 0
  have hnorm₁ : ‖ψ₁‖ = 1 := by
    have hsq : ‖ψ₁‖ ^ 2 = ‖φ₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit :
          ∑ w : SearchWork W₁ K₁ (IterTwiceWork d₁ K₁), ‖ψ₁.ofLp w‖ ^ 2 =
            ∑ w_in : W₁, ∑ q : Fin K₁ × Bool × IterTwiceWork d₁ K₁,
              ‖ψ₁.ofLp ⟨w_in, q⟩‖ ^ 2 :=
        (Fintype.sum_equiv SearchWork.equiv _ (fun p => ‖ψ₁.ofLp ⟨p.1, p.2⟩‖ ^ 2)
          fun ⟨_, _⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hsplit, Finset.sum_eq_single init₁]
      · simp [ψ₁]
      · intro w _ hw; exact Finset.sum_eq_zero fun q _ => by simp [ψ₁, hw]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [norm_run, norm_iterTwiceInit d₁ hK₁, one_pow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hnorm₂ : ‖ψ₂‖ = 1 := by
    have hsq : ‖ψ₂‖ ^ 2 = ‖φ₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit :
          ∑ w : SearchWork W₂ K₂ (IterTwiceWork d₂ K₂), ‖ψ₂.ofLp w‖ ^ 2 =
            ∑ w_in : W₂, ∑ q : Fin K₂ × Bool × IterTwiceWork d₂ K₂,
              ‖ψ₂.ofLp ⟨w_in, q⟩‖ ^ 2 :=
        (Fintype.sum_equiv SearchWork.equiv _ (fun p => ‖ψ₂.ofLp ⟨p.1, p.2⟩‖ ^ 2)
          fun ⟨_, _⟩ => rfl).trans (Fintype.sum_prod_type _)
      rw [hsplit, Finset.sum_eq_single init₂]
      · simp [ψ₂]
      · intro w _ hw; exact Finset.sum_eq_zero fun q _ => by simp [ψ₂, hw]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [norm_run, norm_iterTwiceInit d₂ hK₂, one_pow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have heq₁ : embedParkedState (ι := ι) (V := V) init₁ φ₁ =
      WithLp.toLp 2 (fun p : Option ι × V × SearchWork W₁ K₁ (IterTwiceWork d₁ K₁) =>
        if p.1 = none ∧ p.2.1 = 0 then ψ₁.ofLp p.2.2 else 0) := by
    ext ⟨i, v, ⟨w, q⟩⟩
    by_cases h1 : i = none ∧ v = 0 <;> by_cases h2 : w = init₁ <;>
      simp [embedParkedState_apply, ψ₁, h1, h2]
  have heq₂ : embedParkedState (ι := ι) (V := V) init₂ φ₂ =
      WithLp.toLp 2 (fun p : Option ι × V × SearchWork W₂ K₂ (IterTwiceWork d₂ K₂) =>
        if p.1 = none ∧ p.2.1 = 0 then ψ₂.ofLp p.2.2 else 0) := by
    ext ⟨i, v, ⟨w, q⟩⟩
    by_cases h1 : i = none ∧ v = 0 <;> by_cases h2 : w = init₂ <;>
      simp [embedParkedState_apply, ψ₂, h1, h2]
  have hprob₁ :
      measureProb ψ₁ (univ.filter fun wq => groverOrAcc d₁ K₁ wq = true) =
        measureProb φ₁ (iterTwiceAccept d₁ K₁) := by
    rw [measureProb, measureProb, Finset.sum_filter]
    have hsplit :
        ∑ w : SearchWork W₁ K₁ (IterTwiceWork d₁ K₁),
            (if groverOrAcc d₁ K₁ w = true then ‖ψ₁.ofLp w‖ ^ 2 else 0) =
          ∑ w_in : W₁, ∑ q : Fin K₁ × Bool × IterTwiceWork d₁ K₁,
            (if groverOrAcc d₁ K₁ ⟨w_in, q⟩ = true then ‖ψ₁.ofLp ⟨w_in, q⟩‖ ^ 2 else 0) :=
      (Fintype.sum_equiv SearchWork.equiv _
        (fun p => if groverOrAcc d₁ K₁ ⟨p.1, p.2⟩ = true then ‖ψ₁.ofLp ⟨p.1, p.2⟩‖ ^ 2 else 0)
        fun ⟨_, _⟩ => rfl).trans (Fintype.sum_prod_type _)
    rw [hsplit, Finset.sum_eq_single init₁]
    · simp only [ψ₁, ↓reduceIte, groverOrAcc, decide_eq_true_eq, ← Finset.sum_filter]
      congr 1; ext q; simp
    · intro w _ hw; exact Finset.sum_eq_zero fun q _ => by simp [ψ₁, hw]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprob₂ :
      measureProb ψ₂ (univ.filter fun wq => groverOrAcc d₂ K₂ wq = true) =
        measureProb φ₂ (iterTwiceAccept d₂ K₂) := by
    rw [measureProb, measureProb, Finset.sum_filter]
    have hsplit :
        ∑ w : SearchWork W₂ K₂ (IterTwiceWork d₂ K₂),
            (if groverOrAcc d₂ K₂ w = true then ‖ψ₂.ofLp w‖ ^ 2 else 0) =
          ∑ w_in : W₂, ∑ q : Fin K₂ × Bool × IterTwiceWork d₂ K₂,
            (if groverOrAcc d₂ K₂ ⟨w_in, q⟩ = true then ‖ψ₂.ofLp ⟨w_in, q⟩‖ ^ 2 else 0) :=
      (Fintype.sum_equiv SearchWork.equiv _
        (fun p => if groverOrAcc d₂ K₂ ⟨p.1, p.2⟩ = true then ‖ψ₂.ofLp ⟨p.1, p.2⟩‖ ^ 2 else 0)
        fun ⟨_, _⟩ => rfl).trans (Fintype.sum_prod_type _)
    rw [hsplit, Finset.sum_eq_single init₂]
    · simp only [ψ₂, ↓reduceIte, groverOrAcc, decide_eq_true_eq, ← Finset.sum_filter]
      congr 1; ext q; simp
    · intro w _ hw; exact Finset.sum_eq_zero fun q _ => by simp [ψ₂, hw]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [← hprob₁, ← hprob₂]
  rw [heq₁] at h₁
  rw [heq₂] at h₂
  exact abs_measureProb_orCombine_sub_le (groverOrProg d₁ hK₁ O₁) (groverOrProg d₂ hK₂ O₂) x
    (groverOrInit hK₁ d₁ init₁) (groverOrInit hK₂ d₂ init₂)
    (groverOrAcc d₁ K₁) (groverOrAcc d₂ K₂) ψ₁ ψ₂ hnorm₁ hnorm₂ h₁ h₂

end OrCombine

end Papers.arxiv_2603_16297
