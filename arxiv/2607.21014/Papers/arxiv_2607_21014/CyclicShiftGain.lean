module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21014.CyclicShift

/-!
# Cyclic-Shift Protocol Maximal Leakage Bound, Tightness, and $p = 1/2$ Boundary

This module proves Part (i) of Theorem 4 (`thm:shift_leakage`, equations `eq:shift_max_sum` and
`eq:shift_max`) for Protocol 2 on `completeGraph V` (`arXiv:2607.21014v1`), together with exact
tightness (`shiftMaxLeakage_eq_bound`), the $N = 2$ degenerate case (`shiftMaxLeakage_card_two`),
and the fair-coin boundary (`shiftMaxLeakage_half`). Part (ii) (MI leakage upper bound) and
Remark 6 strict-gain / $N = 3, p = 7/10$ witness results live in
`Papers.arxiv_2607_21014.CyclicShiftMI` and `Papers.arxiv_2607_21014.CyclicShiftRemark6`. All
results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.rOfPos_val`,
  `Papers.arxiv_2607_21014.completeEdgePerm`,
  `Papers.arxiv_2607_21014.completeQueryPerm`,
  `Papers.arxiv_2607_21014.condProb_shiftPartition_eq`: shift-position modular arithmetic and
  law-equivalence bridge between Protocol 1 on `shiftPartition P (rOfPos P n s)` at server `n` and
  Protocol 1 on `P` at server `P.completePartEquiv s`.
* `Papers.arxiv_2607_21014.shiftMaxLeakage_le_logb_avg_polySum`,
  `Papers.arxiv_2607_21014.shiftMaxLeakage_le_closed`,
  `Papers.arxiv_2607_21014.shiftMaxLeakage_half`: Theorem 4(i) maximal-leakage upper bounds
  (`eq:shift_max_sum`, `eq:shift_max`) and $p = 1/2$ boundary.
* `Papers.arxiv_2607_21014.shiftMaxLeakage_eq_bound`,
  `Papers.arxiv_2607_21014.shiftMaxLeakage_card_two`: exact tightness proving equality in
  `eq:shift_max_sum` / `eq:shift_max` for all $N \ge 3$ and $p \in [1/2, 1]$, and exact $0$ for
  $N = 2$.

## Source correspondence

* Theorem 4(i) (`thm:shift_leakage`, equations `eq:shift_max_sum`, `eq:shift_max`, and $p = 1/2$
  boundary) of `main.tex`.

## Formalization Notes

* Contrary to Remark 6 (`rem:shift_gain`, `main.tex:899–900`), equality holds unconditionally in
  `eq:shift_max_sum` and `eq:shift_max` for every $N \ge 3$ and $p \in [1/2, 1]$
  (`shiftMaxLeakage_eq_bound`). See `CyclicShiftRemark6.lean` for the $N = 3, p = 7/10$ witness.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory SimpleGraph PaperLib

section CyclicShiftMaxLeakage

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma finset_sup'_mul_of_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (s.sup' hs fun x ↦ f x * c) = s.sup' hs f * c := by
  refine le_antisymm
    (Finset.sup'_le hs _ fun x hx ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' f hx) hc) ?_
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [← le_div_iff₀ hc_pos]
    exact Finset.sup'_le hs _ fun x hx ↦
      (le_div_iff₀ hc_pos).mpr (Finset.le_sup' (fun x' ↦ f x' * c) hx)

private lemma add_mod_sub_mod {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b) % N + (N - b)) % N = a := by
  rw [Nat.mod_add_mod, add_assoc, add_comm b (N - b), Nat.sub_add_cancel hb.le,
    Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma mod_sub_mod_eq_of_eq {N a s r : ℕ} (hr : r < N) (h : (a + (N - r)) % N = s) :
    r = (a + (N - s)) % N := by
  have h1 : (a + (N - s)) % N = (a + (N - (a + (N - r)) % N)) % N := by rw [h]
  set k := (a + (N - r)) % N
  set q := (a + (N - r)) / N
  have hdiv : N * q + k = a + (N - r) := Nat.div_add_mod (a + (N - r)) N
  have hk : k < N := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le r) hr)
  have hdiff : a + (N - k) = r + N * q := by omega
  have h3 : (a + (N - k)) % N = r := by
    rw [hdiff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  exact h3.symm.trans h1.symm

theorem rOfPos_val (P : SeqIndepPartition (completeGraph V)) (n : V)
    (s : Fin (Fintype.card V)) :
    (rOfPos P n s).val =
      ((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V := by
  have hidx : ((P.completePartEquiv.symm n).val +
      (Fintype.card V - (rOfPos P n s).val)) % Fintype.card V = s.val := by
    have h := shiftPartition_partIdx_rOfPos P n s
    rwa [shiftPartition_partIdx_val] at h
  exact mod_sub_mod_eq_of_eq (rOfPos P n s).isLt hidx

/-- Induced edge-set permutation of `completeGraph V` under a vertex permutation `π`. -/
noncomputable def completeEdgePerm (π : Equiv.Perm V) :
    ↥(completeGraph V).edgeFinset ≃ ↥(completeGraph V).edgeFinset where
  toFun e := ⟨Sym2.map π e.1, by
    induction he : e.1 using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (completeGraph V).mem_edgeFinset.mp (he ▸ e.2)
    exact (completeGraph V).mem_edgeFinset.mpr (π.injective.ne huv)⟩
  invFun e := ⟨Sym2.map π.symm e.1, by
    induction he : e.1 using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (completeGraph V).mem_edgeFinset.mp (he ▸ e.2)
    exact (completeGraph V).mem_edgeFinset.mpr (π.symm.injective.ne huv)⟩
  left_inv e := Subtype.ext (by
    rcases e with ⟨d, _⟩
    induction d using Sym2.ind with | _ u v =>
    simp)
  right_inv e := Subtype.ext (by
    rcases e with ⟨d, _⟩
    induction d using Sym2.ind with | _ u v =>
    simp)

private lemma completeEdgePerm_apply_val (π : Equiv.Perm V)
    (e : ↥(completeGraph V).edgeFinset) :
    ((completeEdgePerm π e : ↥(completeGraph V).edgeFinset) : Sym2 V) = Sym2.map π e.1 := rfl

/-- Induced query-vector bijection between `n₀` and `n = π n₀` on `completeGraph V`. -/
noncomputable def completeQueryPerm (π : Equiv.Perm V) {n₀ n : V} (hperm : π n₀ = n) :
    (↥((completeGraph V).neighborFinset n₀) → ZMod 2) ≃
      (↥((completeGraph V).neighborFinset n) → ZMod 2) where
  toFun q₀ m := q₀ ⟨π.symm m.1, ((completeGraph V).mem_neighborFinset _ _).mpr (by
    have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
    intro h
    have h' := congrArg π h
    rw [Equiv.apply_symm_apply, hperm] at h'
    exact hne h')⟩
  invFun q m := q ⟨π m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
    (hperm ▸ π.injective.ne ((completeGraph V).mem_neighborFinset _ _ |>.mp m.2))⟩
  left_inv q₀ := funext fun m ↦ by simp
  right_inv q := funext fun m ↦ by simp

/-- Bridge relating Protocol 1 on `shiftPartition P r` at vertex `n` (`shiftPosEquiv P n s = r`) to
Protocol 1 on `P` at vertex `P.completePartEquiv s`: joint `(θ, Q_n)` law equivalence. -/
theorem condProb_shiftPartition_eq (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (s : Fin (Fintype.card V)) :
    let n₀ := P.completePartEquiv s
    let δ : Fin (Fintype.card V) :=
      ⟨((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V,
        Nat.mod_lt _ (Fin.pos s)⟩
    let π := shiftVertexPerm P δ
    ∃ hperm : π n₀ = n,
    ∀ e q,
      (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} =
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = (completeEdgePerm π).symm e ∧
            query P n₀ ω = (completeQueryPerm π hperm).symm q} := by
  intro n₀ δ π
  have hperm : π n₀ = n := by
    rw [show π = shiftVertexPerm P δ from rfl, show n₀ = P.completePartEquiv s from rfl,
      shiftVertexPerm_completePartEquiv]
    conv_rhs => rw [← P.completePartEquiv.apply_symm_apply n]
    congr 1; ext; simp only [shiftIndexEquiv_apply_val, δ]
    have ha := (P.completePartEquiv.symm n).isLt
    rw [Nat.add_mod_mod, add_left_comm,
      Nat.add_sub_cancel' s.isLt.le, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  refine ⟨hperm, fun e q ↦ ?_⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  let eEdge := completeEdgePerm π
  let eQ := completeQueryPerm π hperm
  let φ : ProtocolOutcome (completeGraph V) ≃ ProtocolOutcome (completeGraph V) :=
    { toFun := fun ω ↦
        ⟨eEdge ω.desiredEdge,
         fun e' ↦ ω.storedFile (eEdge.symm e'),
         fun v ↦ ω.clientCoin (π.symm v)⟩
      invFun := fun ω ↦
        ⟨eEdge.symm ω.desiredEdge,
         fun e' ↦ ω.storedFile (eEdge e'),
         fun v ↦ ω.clientCoin (π v)⟩
      left_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.symm_apply_apply _ _)
        (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
      right_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.apply_symm_apply _ _)
        (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  have hmeas : ∀ ω : ProtocolOutcome (completeGraph V),
      (protocolMeasure (completeGraph V) p).real {φ ω} =
        (protocolMeasure (completeGraph V) p).real {ω} := fun ω ↦ by
    have hprod : (∏ v : V, if (φ ω).clientCoin v = 0 then p else 1 - p) =
        ∏ v : V, if ω.clientCoin v = 0 then p else 1 - p :=
      Equiv.prod_comp π.symm (fun v ↦ if ω.clientCoin v = 0 then p else 1 - p)
    rw [protocolMeasure_real_singleton hE hp, protocolMeasure_real_singleton hE hp, hprod]
  have hiff : ∀ ω : ProtocolOutcome (completeGraph V),
      ((φ ω).desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n (φ ω) = q) ↔
      (ω.desiredEdge = eEdge.symm e ∧ query P n₀ ω = eQ.symm q) := by
    intro ω
    refine and_congr ?_ ?_
    · change eEdge ω.desiredEdge = e ↔ ω.desiredEdge = eEdge.symm e
      exact (eEdge.eq_symm_apply).symm
    · have hq_eq : ∀ m : ↥((completeGraph V).neighborFinset n₀),
          query (shiftPartition P (rOfPos P n s)) n (φ ω) ⟨π m.1, by
            have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
            exact ((completeGraph V).mem_neighborFinset _ _).mpr (hperm ▸ π.injective.ne hne)⟩ =
          query P n₀ ω m := by
        intro m
        rw [query_apply, query_apply]
        have hr_eq : (rOfPos P n s).val =
            ((shiftIndexEquiv V δ (P.completePartEquiv.symm n₀)).val +
              (Fintype.card V - s.val)) % Fintype.card V := by
          have hn_eq : (P.completePartEquiv.symm n).val =
              (shiftIndexEquiv V δ (P.completePartEquiv.symm n₀)).val := by
            rw [← hperm]
            simp only [π, shiftVertexPerm_completePartEquiv, n₀, Equiv.symm_apply_apply]
          rw [rOfPos_val, hn_eq]
        have hm_idx :
            ((shiftPartition P (rOfPos P n s)).partIdx (π m.1)).val = (P.partIdx m.1).val := by
          have hm_v : m.1 = P.completePartEquiv (P.completePartEquiv.symm m.1) :=
            (Equiv.apply_symm_apply _ _).symm
          conv_lhs => rw [hm_v, show π = shiftVertexPerm P δ from rfl,
            shiftVertexPerm_completePartEquiv,
            shiftPartition_partIdx_completePartEquiv_val, shiftIndexEquiv_symm_apply_val, hr_eq]
          simp only [shiftIndexEquiv_apply_val, n₀, Equiv.symm_apply_apply]
          have hsr : ((s.val + δ.val) % Fintype.card V + (Fintype.card V - s.val)) %
              Fintype.card V = δ.val := by
            rw [add_comm s.val δ.val]
            exact add_mod_sub_mod δ.isLt s.isLt
          change (((P.completePartEquiv.symm m.1).val + δ.val) % Fintype.card V +
              (Fintype.card V - ((s.val + δ.val) % Fintype.card V +
                (Fintype.card V - s.val)) % Fintype.card V)) % Fintype.card V =
            (P.partIdx m.1).val
          rw [hsr, add_mod_sub_mod (P.completePartEquiv.symm m.1).isLt δ.isLt]
          conv_rhs => rw [hm_v, P.partIdx_completePartEquiv]
        have hlt : (shiftPartition P (rOfPos P n s)).partIdx n <
            (shiftPartition P (rOfPos P n s)).partIdx (π m.1) ↔
            P.partIdx n₀ < P.partIdx m.1 := by
          rw [Fin.lt_def, Fin.lt_def, shiftPartition_partIdx_rOfPos, hm_idx,
            show (P.partIdx n₀).val = s.val from P.partIdx_completePartEquiv s]
        by_cases hcmp : P.partIdx n₀ < P.partIdx m.1
        · have hcmp' : (shiftPartition P (rOfPos P n s)).partIdx n <
              (shiftPartition P (rOfPos P n s)).partIdx (π m.1) := hlt.mpr hcmp
          change (if _ then _ else _) = if _ then _ else _
          simp only [hcmp', hcmp, ↓reduceIte]
          change ω.clientCoin (π.symm n) = ω.clientCoin n₀
          rw [← hperm, Equiv.symm_apply_apply]
        · have hcmp' : ¬ (shiftPartition P (rOfPos P n s)).partIdx n <
              (shiftPartition P (rOfPos P n s)).partIdx (π m.1) := mt hlt.mp hcmp
          change (if _ then _ else _) = if _ then _ else _
          simp only [hcmp', hcmp, ↓reduceIte]
          change ω.clientCoin (π.symm (π m.1)) +
              (if ((eEdge ω.desiredEdge : ↥(completeGraph V).edgeFinset) : Sym2 V) =
                  s(π m.1, n) then 1 else 0) =
            ω.clientCoin m.1 +
              (if (ω.desiredEdge : Sym2 V) = s(m.1, n₀) then 1 else 0)
          rw [Equiv.symm_apply_apply]
          congr 1
          have hed : ((eEdge ω.desiredEdge : ↥(completeGraph V).edgeFinset) : Sym2 V) =
              s(π m.1, n) ↔ (ω.desiredEdge : Sym2 V) = s(m.1, n₀) := by
            rw [← hperm, completeEdgePerm_apply_val]
            rcases ω with ⟨d, W, c⟩
            induction d.1 using Sym2.ind with | _ a b =>
            change Sym2.map π s(a, b) = s(π m.1, π n₀) ↔ s(a, b) = s(m.1, n₀)
            rw [show Sym2.map π s(a, b) = s(π a, π b) from rfl]
            simp only [Sym2.eq_iff, π.injective.eq_iff]
          rw [if_congr hed rfl rfl]
      constructor
      · intro h
        ext m
        rw [← hq_eq m, h]
        rfl
      · intro h
        ext m'
        let m : ↥((completeGraph V).neighborFinset n₀) :=
          ⟨π.symm m'.1, ((completeGraph V).mem_neighborFinset _ _).mpr (by
            have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m'.2
            intro heq
            have h' := congrArg π heq
            rw [Equiv.apply_symm_apply, hperm] at h'
            exact hne h')⟩
        have hm' : (⟨π m.1, by
            have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
            exact ((completeGraph V).mem_neighborFinset _ _).mpr
              (hperm ▸ π.injective.ne hne)⟩ :
            ↥((completeGraph V).neighborFinset n)) = m' :=
          Subtype.ext (π.apply_symm_apply m'.1)
        have h1 := hq_eq m
        have h2 := congrFun h m
        change query P n₀ ω m =
          q ⟨π m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
            (hperm ▸ π.injective.ne ((completeGraph V).mem_neighborFinset _ _ |>.mp m.2))⟩ at h2
        rw [hm'] at h1 h2
        exact h1.trans h2
  rw [protocolMeasure_real_eq_sum hE hp, protocolMeasure_real_eq_sum hE hp, ← φ.sum_comp]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hmeas ω]
  exact if_ctx_congr (hiff ω) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- For every shift position `s`, the sum over all `q` of `sup'_e P_s(Q_n = q | θ = e)` equals
`2 ^ (maxLeakage P p (P.completePartEquiv s))`. -/
private lemma sum_sup'_shiftPartition (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (n : V) (s : Fin (Fintype.card V)) :
    (∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
          (Finset.Nonempty.to_subtype (edgeFinset_nonempty_completeGraph hN)))
        fun e : ↥(completeGraph V).edgeFinset ↦
          (protocolMeasure (completeGraph V) p).real
            {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
            ((completeGraph V).edgeFinset.card : ℝ)⁻¹) =
      2 ^ maxLeakage P p (P.completePartEquiv s) := by
  have hE := edgeFinset_nonempty_completeGraph hN
  have hK_ne : ((completeGraph V).edgeFinset.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
  obtain ⟨hperm, hcond⟩ := condProb_shiftPartition_eq hN P hp n s
  let n₀ := P.completePartEquiv s
  let δ : Fin (Fintype.card V) :=
    ⟨((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V,
      Nat.mod_lt _ (Fin.pos s)⟩
  let π := shiftVertexPerm P δ
  let eEdge := completeEdgePerm π
  let eQ := completeQueryPerm π hperm
  have hmax :
      (∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
          fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹) =
      ∑ q₀ : ↥((completeGraph V).neighborFinset n₀) → ZMod 2,
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
          fun e : ↥(completeGraph V).edgeFinset ↦
            downQueryProb P p n₀ (queryDecompEquiv P n₀ q₀).1 *
              upQueryCondProb P p n₀ e (queryDecompEquiv P n₀ q₀).2 := by
    rw [← eQ.sum_comp]
    refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
    refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) (Finset.sup'_le _ _ fun e₀ _ ↦ ?_)
    · rw [hcond e (eQ q₀), eQ.symm_apply_apply,
        prob_desiredEdge_query P hE hp n₀ (eEdge.symm e) q₀, mul_assoc,
        mul_div_cancel_left₀ _ hK_ne]
      exact Finset.le_sup' (fun e' : ↥(completeGraph V).edgeFinset ↦
        downQueryProb P p n₀ (queryDecompEquiv P n₀ q₀).1 *
          upQueryCondProb P p n₀ e' (queryDecompEquiv P n₀ q₀).2) (Finset.mem_univ (eEdge.symm e))
    · have hle := Finset.le_sup' (fun e : ↥(completeGraph V).edgeFinset ↦
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = eQ q₀} /
          ((completeGraph V).edgeFinset.card : ℝ)⁻¹) (Finset.mem_univ (eEdge e₀))
      have hcond' := hcond (eEdge e₀) (eQ q₀)
      rw [eEdge.symm_apply_apply, eQ.symm_apply_apply,
        prob_desiredEdge_query P hE hp n₀ e₀ q₀] at hcond'
      rw [hcond', mul_assoc, mul_div_cancel_left₀ _ hK_ne] at hle
      exact hle
  have hpos : 0 < ∑ q₀ : ↥((completeGraph V).neighborFinset n₀) → ZMod 2,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
        downQueryProb P p n₀ (queryDecompEquiv P n₀ q₀).1 *
          upQueryCondProb P p n₀ e (queryDecompEquiv P n₀ q₀).2 := by
    have ⟨e₀, he₀⟩ := hE
    have hsum1 : (∑ q₀ : ↥((completeGraph V).neighborFinset n₀) → ZMod 2,
        downQueryProb P p n₀ (queryDecompEquiv P n₀ q₀).1 *
          upQueryCondProb P p n₀ ⟨e₀, he₀⟩ (queryDecompEquiv P n₀ q₀).2) = 1 := by
      have heqv := (queryDecompEquiv P n₀).sum_comp (fun z ↦
        downQueryProb P p n₀ z.1 * upQueryCondProb P p n₀ ⟨e₀, he₀⟩ z.2)
      rw [Fintype.sum_prod_type] at heqv
      simp_rw [← Finset.mul_sum, sum_upQueryCondProb_eq_one, mul_one, sum_downQueryProb_eq_one]
        at heqv
      exact heqv
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = _ := hsum1.symm
      _ ≤ _ := Finset.sum_le_sum fun q₀ _ ↦ Finset.le_sup' (fun e : ↥(completeGraph V).edgeFinset ↦
        downQueryProb P p n₀ (queryDecompEquiv P n₀ q₀).1 *
          upQueryCondProb P p n₀ e (queryDecompEquiv P n₀ q₀).2) (Finset.mem_univ ⟨e₀, he₀⟩)
  rw [hmax, maxLeakage_eq_logb_sum_sup_query P hE hp n₀,
    Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-- Theorem 4(i) (`thm:shift_leakage`, `eq:shift_max_sum`): maximal leakage under Protocol 2 is at
most $\log_2\!\left(\frac{1}{N}\sum_{s=1}^N \frac{p + p^{s-1}(1-2p)}{1-p}\right)$, written here in
singularity-free polynomial sum form valid on all of `[1/2, 1]` when `3 ≤ Fintype.card V`. -/
theorem shiftMaxLeakage_le_logb_avg_polySum (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (n : V) :
    shiftMaxLeakage P p n ≤
      Real.logb 2 ((Fintype.card V : ℝ)⁻¹ *
        ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val) := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hN2 : 2 ≤ Fintype.card V := by omega
  have hE := edgeFinset_nonempty_completeGraph hN2
  have : Nonempty ↥(completeGraph V).edgeFinset := Finset.Nonempty.to_subtype hE
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN2 hp01
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [shiftMaxLeakage_def, InformationTheory.maximalLeakageRV_def,
    InformationTheory.maximalLeakageRVSum_eq_sum_sup', ← Real.logb]
  have hsum_pos : 0 < ∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
      Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
        if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) = 0 then 0
        else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
          (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) := by
    have h1 := InformationTheory.one_le_maximalLeakageRVSum
      (U := shiftDesiredEdge) (V := shiftQuery P n) (P := shiftMeasure V p)
      Measurable.of_discrete Measurable.of_discrete
    rw [InformationTheory.maximalLeakageRVSum_eq_sum_sup'] at h1
    exact lt_of_lt_of_le zero_lt_one h1
  refine Real.logb_le_logb_of_le (by norm_num) hsum_pos ?_
  have hle_avg :
      (∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
        Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
          if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) = 0 then 0
          else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
            (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e})) ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        ∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
          Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
    have hstep : ∀ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
        (Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
          if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) = 0 then 0
          else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
            (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e})) ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
      intro q
      refine Finset.sup'_le _ _ fun e _ ↦ ?_
      have hpos_K : (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) ≠ 0 := by
        rw [shiftDesiredEdge_prob hN2 hp01 e]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos_K, condProb_shiftQuery_eq_avg hN2 P hp01 n e q]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hNpos.le
      exact Finset.le_sup' (fun e' : ↥(completeGraph V).edgeFinset ↦
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e' ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
          ((completeGraph V).edgeFinset.card : ℝ)⁻¹) (Finset.mem_univ e)
    calc (∑ q, _) ≤ ∑ q, ((Fintype.card V : ℝ)⁻¹ * ∑ s, _) :=
          Finset.sum_le_sum fun q _ ↦ hstep q
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ q, ∑ s, _ := (Finset.mul_sum _ _ _).symm
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ s, ∑ q, _ := by rw [Finset.sum_comm]
  refine hle_avg.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_sup'_shiftPartition hN2 P hp01 n s, maxLeakage_completeGraph_eq_polySum hN P hp s,
    Real.rpow_logb (by norm_num) (by norm_num) (maxLeakagePolySum_pos (by linarith [hp.1]) _)]

private lemma sum_maxLeakagePolySum_eq {p : ℝ} (hp1 : p ≠ 1) {N : ℕ} (hN : 0 < N) :
    (N : ℝ)⁻¹ * ∑ s : Fin N, maxLeakagePolySum p s.val =
      p / (1 - p) + (1 - 2 * p) * (1 - p ^ N) / (N * (1 - p) ^ 2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hgeom : (1 - p) * ∑ s : Fin N, p ^ s.val = 1 - p ^ N := by
    rw [Fin.sum_univ_eq_sum_range]
    clear hN_ne hden hN
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum : ∑ s : Fin N, maxLeakagePolySum p s.val =
      ((N : ℝ) * p + (1 - 2 * p) * ∑ s : Fin N, p ^ s.val) / (1 - p) := by
    simp_rw [maxLeakagePolySum_eq_div hp1]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp_rw [mul_comm (p ^ _) (1 - 2 * p), ← Finset.mul_sum]
  rw [hsum]
  have h1 : (N : ℝ)⁻¹ * (((N : ℝ) * p + (1 - 2 * p) * ∑ s : Fin N, p ^ s.val) / (1 - p)) =
      p / (1 - p) + (1 - 2 * p) * ((1 - p) * ∑ s : Fin N, p ^ s.val) / (N * (1 - p) ^ 2) := by
    field_simp [hN_ne, hden]
  rw [h1, hgeom]

/-- Theorem 4(i) (`thm:shift_leakage`, `eq:shift_max`): closed-form upper bound
$\varepsilon_{\mathrm{shift}}^{\max} \le \log_2\!\left[\frac{p}{1 - p} +
\frac{(1 - 2p)(1 - p^N)}{N(1 - p)^2}\right]$ for $N \ge 3$ and $p \in [1/2, 1)$. -/
theorem shiftMaxLeakage_le_closed (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Ico (1 / 2 : ℝ) 1) (n : V) :
    shiftMaxLeakage P p n ≤
      Real.logb 2 (p / (1 - p) + (1 - 2 * p) * (1 - p ^ Fintype.card V) /
        ((Fintype.card V : ℝ) * (1 - p) ^ 2)) := by
  have h := shiftMaxLeakage_le_logb_avg_polySum hN P ⟨hp.1, hp.2.le⟩ n
  rwa [sum_maxLeakagePolySum_eq hp.2.ne (by omega)] at h

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma exists_coin_of_downQueryProb_ne_zero (P : SeqIndepPartition (completeGraph V))
    (p : ℝ) (n : V) {qd : ↥(P.downstreamNeighbors n) → ZMod 2}
    (hqd : downQueryProb P p n qd ≠ 0) :
    ∃ b : ZMod 2, (fun _ : ↥(P.downstreamNeighbors n) ↦ b) = qd := by
  by_cases hemp : P.downstreamNeighbors n = ∅
  · have his : IsEmpty ↥(P.downstreamNeighbors n) := by rw [hemp]; infer_instance
    exact ⟨0, Subsingleton.elim _ _⟩
  · rw [downQueryProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hemp] at hqd
    by_cases h0 : qd = 0
    · subst h0; exact ⟨0, rfl⟩
    · by_cases h1 : qd = 1
      · subst h1; exact ⟨1, rfl⟩
      · exact absurd (by simp [h0, h1]) hqd

/-- Exact tightness of Theorem 4(i) (refuting Remark 6): for every $N \ge 3$, every
$p \in [1/2, 1]$, and every query $q$, there exists a single edge $e^*$ maximizing
$P_s(Q_n = q \mid \theta = e)$ simultaneously across all shift positions $s \in \mathrm{Fin}\ N$,
so equality holds in `eq:shift_max_sum` and `eq:shift_max`. -/
theorem shiftMaxLeakage_eq_bound (hN : 3 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (n : V) :
    shiftMaxLeakage P p n =
      Real.logb 2 ((Fintype.card V : ℝ)⁻¹ *
        ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val) := by
  refine le_antisymm (shiftMaxLeakage_le_logb_avg_polySum hN P hp n) ?_
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hN2 : 2 ≤ Fintype.card V := by omega
  have hE := edgeFinset_nonempty_completeGraph hN2
  have : Nonempty ↥(completeGraph V).edgeFinset := Finset.Nonempty.to_subtype hE
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN2 hp01
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  let N := Fintype.card V
  let a := (P.completePartEquiv.symm n).val
  let offset : V → ℕ := fun m ↦ ((P.completePartEquiv.symm m).val + (N - a)) % N
  have hoff_range : ∀ m : ↥((completeGraph V).neighborFinset n),
      1 ≤ offset m.1 ∧ offset m.1 < N := by
    intro m
    have hlt : offset m.1 < N := Nat.mod_lt _ (by omega)
    have hne0 : offset m.1 ≠ 0 := by
      intro h0
      have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
      apply hne
      have hb : (P.completePartEquiv.symm m.1).val < N := (P.completePartEquiv.symm m.1).isLt
      have ha : a < N := (P.completePartEquiv.symm n).isLt
      have h1 : (((P.completePartEquiv.symm m.1).val + (N - a)) % N + a) % N = (0 + a) % N :=
        congrArg (fun x ↦ (x + a) % N) h0
      have h2 : (((P.completePartEquiv.symm m.1).val + (N - a)) % N + a) % N =
          (P.completePartEquiv.symm m.1).val := by
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel ha.le, Nat.add_mod_right,
          Nat.mod_eq_of_lt hb]
      rw [h2, zero_add, Nat.mod_eq_of_lt ha] at h1
      exact P.completePartEquiv.symm.injective (Fin.ext h1.symm)
    exact ⟨Nat.pos_of_ne_zero hne0, hlt⟩
  have hup_iff : ∀ (s : Fin N) (m : ↥((completeGraph V).neighborFinset n)),
      m.1 ∈ (shiftPartition P (rOfPos P n s)).upstreamNeighbors n ↔ N - s.val ≤ offset m.1 := by
    intro s m
    have hadj : (completeGraph V).Adj n m.1 := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
    rw [(shiftPartition P (rOfPos P n s)).mem_upstreamNeighbors_iff, Fin.lt_def,
      shiftPartition_partIdx_rOfPos, shiftPartition_partIdx_val, rOfPos_val]
    set b := (P.completePartEquiv.symm m.1).val
    have ha : a < N := (P.completePartEquiv.symm n).isLt
    have hs : s.val < N := s.isLt
    have hmod_val : (b + (N - (a + (N - s.val)) % N)) % N = (offset m.1 + s.val) % N := by
      have hmod1 : (b + (N - (a + (N - s.val)) % N)) % N = (b + (N - a) + s.val) % N := by
        have hlt_mod : (a + (N - s.val)) % N < N := Nat.mod_lt _ (by omega)
        set r0 := (a + (N - s.val)) % N
        set q0 := (a + (N - s.val)) / N
        have hdiv : N * q0 + r0 = a + (N - s.val) := Nat.div_add_mod (a + (N - s.val)) N
        have h1 : (N - a) + a = N := Nat.sub_add_cancel ha.le
        have h2 : (N - s.val) + s.val = N := Nat.sub_add_cancel hs.le
        have h3 : (N - r0) + r0 = N := Nat.sub_add_cancel hlt_mod.le
        have hsum_eq : b + (N - r0) + N * 1 = b + (N - a) + s.val + N * q0 := by
          refine add_right_cancel (b := a + (N - s.val)) ?_
          calc (b + (N - r0) + N * 1) + (a + (N - s.val))
              = b + (N - r0) + N + (N * q0 + r0) := by rw [hdiv]; ring
            _ = b + ((N - r0) + r0) + N + N * q0 := by ring
            _ = b + N + N + N * q0 := by rw [h3]
            _ = b + ((N - a) + a) + ((N - s.val) + s.val) + N * q0 := by rw [h1, h2]
            _ = (b + (N - a) + s.val + N * q0) + (a + (N - s.val)) := by ring
        calc (b + (N - r0)) % N
            = (b + (N - r0) + N * 1) % N := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = (b + (N - a) + s.val + N * q0) % N := by rw [hsum_eq]
          _ = (b + (N - a) + s.val) % N := Nat.add_mul_mod_self_left _ _ _
      rw [hmod1, show offset m.1 = (b + (N - a)) % N from rfl, Nat.mod_add_mod]
    have hiff_lt : (b + (N - (a + (N - s.val)) % N)) % N < s.val ↔ N - s.val ≤ offset m.1 := by
      rw [hmod_val]
      obtain ⟨hm_ge1, hm_lt⟩ := hoff_range m
      by_cases hcmp : N - s.val ≤ offset m.1
      · have hsum_ge : N ≤ offset m.1 + s.val := by omega
        have hmod_lt : (offset m.1 + s.val) % N = offset m.1 + s.val - N := by
          have : offset m.1 + s.val - N < N := by omega
          calc (offset m.1 + s.val) % N
              = (offset m.1 + s.val - N + N) % N := by rw [Nat.sub_add_cancel hsum_ge]
            _ = (offset m.1 + s.val - N) % N := Nat.add_mod_right _ _
            _ = offset m.1 + s.val - N := Nat.mod_eq_of_lt this
        rw [hmod_lt]
        simp only [hcmp, iff_true]
        omega
      · have hsum_lt : offset m.1 + s.val < N := by omega
        rw [Nat.mod_eq_of_lt hsum_lt]
        simp only [hcmp, iff_false, not_lt]
        omega
    simpa [hadj, a, b, N] using hiff_lt
  have hU_lt_fn : ∀ Ps : SeqIndepPartition (completeGraph V),
      Ps.upstreamDeg n < (completeGraph V).edgeFinset.card := by
    intro Ps
    have hsub : Ps.upstreamNeighbors n ⊆ Finset.univ.erase n := fun m hm ↦
      Finset.mem_erase.mpr ⟨((Ps.mem_upstreamNeighbors_iff.mp hm).1.ne'), Finset.mem_univ _⟩
    have hle_n : Ps.upstreamDeg n ≤ N - 1 := by
      rw [Ps.upstreamDeg_def]
      calc (Ps.upstreamNeighbors n).card ≤ (Finset.univ.erase n).card := Finset.card_le_card hsub
        _ = N - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ]
    rw [card_edgeFinset_completeGraph]
    have hdvd : 2 ∣ N * (N - 1) := by
      rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    exact (Nat.lt_div_iff_mul_lt' hdvd _).mpr (by
      have : 2 * (N - 1) < N * (N - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega)
  have hcommon : ∀ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
      ∃ e₀ : ↥(completeGraph V).edgeFinset, ∀ s : Fin N,
        (protocolMeasure (completeGraph V) p).real
            {ω | ω.desiredEdge = e₀ ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
            ((completeGraph V).edgeFinset.card : ℝ)⁻¹ =
          Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
    intro q
    have hK_ne : ((completeGraph V).edgeFinset.card : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
    by_cases hq0 : q = 0
    · subst hq0
      let u₁ := P.completePartEquiv ⟨(a + 1) % N, Nat.mod_lt _ (by omega)⟩
      let u₂ := P.completePartEquiv ⟨(a + 2) % N, Nat.mod_lt _ (by omega)⟩
      have hu12 : u₁ ≠ u₂ := fun h ↦ by
        have heq := congrArg Fin.val (P.completePartEquiv.injective h)
        change (a + 1) % N = (a + 2) % N at heq
        have ha : a < N := (P.completePartEquiv.symm n).isLt
        have heq' : ((a + 1) % N + (N - a)) % N = ((a + 2) % N + (N - a)) % N := by
          rw [heq]
        have h1 : ((a + 1) % N + (N - a)) % N = 1 := by
          rw [Nat.mod_add_mod, add_right_comm, Nat.add_sub_cancel' ha.le, add_comm,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : ((a + 2) % N + (N - a)) % N = 2 := by
          rw [Nat.mod_add_mod, add_right_comm, Nat.add_sub_cancel' ha.le, add_comm,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have hu1n : u₁ ≠ n := fun h ↦ by
        have h' : (P.completePartEquiv.symm u₁).val = a :=
          congrArg Fin.val (congrArg P.completePartEquiv.symm h)
        simp only [u₁, Equiv.symm_apply_apply] at h'
        have ha : a < N := (P.completePartEquiv.symm n).isLt
        have h1 : ((a + 1) % N + (N - a)) % N = (a + (N - a)) % N := by
          change (a + 1) % N = a at h'
          rw [h']
        have hL : ((a + 1) % N + (N - a)) % N = 1 := by
          rw [Nat.mod_add_mod, add_right_comm, Nat.add_sub_cancel' ha.le, add_comm,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hR : (a + (N - a)) % N = 0 := by
          rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]
        omega
      have hu2n : u₂ ≠ n := fun h ↦ by
        have h' : (P.completePartEquiv.symm u₂).val = a :=
          congrArg Fin.val (congrArg P.completePartEquiv.symm h)
        simp only [u₂, Equiv.symm_apply_apply] at h'
        have ha : a < N := (P.completePartEquiv.symm n).isLt
        have h1 : ((a + 2) % N + (N - a)) % N = (a + (N - a)) % N := by
          change (a + 2) % N = a at h'
          rw [h']
        have hL : ((a + 2) % N + (N - a)) % N = 2 := by
          rw [Nat.mod_add_mod, add_right_comm, Nat.add_sub_cancel' ha.le, add_comm,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hR : (a + (N - a)) % N = 0 := by
          rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]
        omega
      let e₀ : ↥(completeGraph V).edgeFinset :=
        ⟨s(u₁, u₂), (completeGraph V).mem_edgeFinset.mpr hu12⟩
      refine ⟨e₀, fun s ↦ ?_⟩
      let Ps := shiftPartition P (rOfPos P n s)
      have he₀_not : (e₀ : Sym2 V) ∉ Ps.upstreamEdges n := by
        intro hmem
        obtain ⟨m, _, hm_eq⟩ := Ps.mem_upstreamEdges_iff.mp hmem
        rcases Sym2.eq_iff.mp hm_eq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hu2n h2.symm
        · exact hu1n h2.symm
      have hq0d : (queryDecompEquiv Ps n 0).1 = 0 := congrArg Prod.fst (queryDecompEquiv_zero Ps n)
      have hq0u : (queryDecompEquiv Ps n 0).2 = 0 := congrArg Prod.snd (queryDecompEquiv_zero Ps n)
      have hmul : ∀ e : ↥(completeGraph V).edgeFinset,
          (protocolMeasure (completeGraph V) p).real
            {ω | ω.desiredEdge = e ∧ query Ps n ω = 0} /
            ((completeGraph V).edgeFinset.card : ℝ)⁻¹ =
          upQueryCondProb Ps p n e 0 * downQueryProb Ps p n 0 := fun e ↦ by
        rw [prob_desiredEdge_query Ps hE hp01 n e 0, mul_assoc,
          mul_div_cancel_left₀ _ hK_ne, hq0d, hq0u, mul_comm]
      have hsup_eq :
          (Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query Ps n ω = 0} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹) =
            downQueryProb Ps p n 0 *
              Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
                upQueryCondProb Ps p n e 0 := by
        simp_rw [hmul]
        rw [finset_sup'_mul_of_nonneg _ _ (downQueryProb_nonneg Ps hp01 n 0), mul_comm]
      have he₀_val :
          (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e₀ ∧ query Ps n ω = 0} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹ =
            downQueryProb Ps p n 0 * upQueryCondProb Ps p n e₀ 0 := by
        rw [prob_desiredEdge_query Ps hE hp01 n e₀ 0, mul_assoc,
          mul_div_cancel_left₀ _ hK_ne, hq0d, hq0u]
      rw [he₀_val, hsup_eq]
      congr 1
      have hU_lt : Ps.upstreamDeg n < (completeGraph V).edgeFinset.card := hU_lt_fn Ps
      have hup_e0 : upQueryCondProb Ps p n e₀ 0 = p ^ Ps.upstreamDeg n := by
        rw [upQueryCondProb_of_not_mem_upstreamEdges Ps p n he₀_not 0, noHitUpProb_def,
          hammingNorm_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [hup_e0, sup'_upQueryCondProb_zero_of_lt Ps hE hp hU_lt]
    · have hex : ∃ m : ↥((completeGraph V).neighborFinset n), q m ≠ 0 := by
        by_contra hall; push Not at hall; exact hq0 (funext hall)
      let S₁ : Finset ↥((completeGraph V).neighborFinset n) :=
        Finset.univ.filter fun m ↦ q m ≠ 0
      have hS₁ : S₁.Nonempty := by
        obtain ⟨m, hm⟩ := hex; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
      let S₁_off : Finset ℕ := S₁.image (fun m ↦ offset m.1)
      have hS₁_off : S₁_off.Nonempty := hS₁.image _
      obtain ⟨m₀, hm₀_mem, hm₀_off⟩ := Finset.mem_image.mp (Finset.max'_mem S₁_off hS₁_off)
      have hm₀_q : q m₀ = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hm₀_mem).2
      have hmax_off : ∀ m : ↥((completeGraph V).neighborFinset n),
          q m ≠ 0 → offset m.1 ≤ offset m₀.1 := fun m hm ↦ by
        rw [hm₀_off]
        exact Finset.le_max' S₁_off _ (Finset.mem_image.mpr
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩, rfl⟩)
      have hm₀_ne : m₀.1 ≠ n := ((completeGraph V).mem_neighborFinset _ _ |>.mp m₀.2).symm
      let e₀ : ↥(completeGraph V).edgeFinset :=
        ⟨s(m₀.1, n), (completeGraph V).mem_edgeFinset.mpr hm₀_ne⟩
      refine ⟨e₀, fun s ↦ ?_⟩
      let Ps := shiftPartition P (rOfPos P n s)
      let qd := (queryDecompEquiv Ps n q).1
      let qu := (queryDecompEquiv Ps n q).2
      have hmul : ∀ e : ↥(completeGraph V).edgeFinset,
          (protocolMeasure (completeGraph V) p).real
            {ω | ω.desiredEdge = e ∧ query Ps n ω = q} /
            ((completeGraph V).edgeFinset.card : ℝ)⁻¹ =
          upQueryCondProb Ps p n e qu * downQueryProb Ps p n qd := fun e ↦ by
        rw [prob_desiredEdge_query Ps hE hp01 n e q, mul_assoc, mul_div_cancel_left₀ _ hK_ne]
        simp [qd, qu, mul_comm]
      have hsup_eq :
          (Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            (protocolMeasure (completeGraph V) p).real
              {ω | ω.desiredEdge = e ∧ query Ps n ω = q} /
              ((completeGraph V).edgeFinset.card : ℝ)⁻¹) =
            downQueryProb Ps p n qd *
              Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
                upQueryCondProb Ps p n e qu := by
        simp_rw [hmul]
        rw [finset_sup'_mul_of_nonneg _ _ (downQueryProb_nonneg Ps hp01 n qd), mul_comm]
      by_cases hdown0 : downQueryProb Ps p n qd = 0
      · rw [hmul e₀, hsup_eq, hdown0, mul_zero, zero_mul]
      · obtain ⟨b, hb⟩ := exists_coin_of_downQueryProb_ne_zero Ps p n hdown0
        let ω₀ : ProtocolOutcome (completeGraph V) :=
          ⟨e₀, fun _ ↦ 0, fun v ↦
            if v = n then b
            else if hv : v ∈ Ps.upstreamNeighbors n then
              qu ⟨v, hv⟩ + (if (e₀ : Sym2 V) = s(v, n) then 1 else 0)
            else 0⟩
        have hqd_ω₀ : queryDown Ps n ω₀ = qd := by
          ext m
          rw [queryDown_apply]
          dsimp only [ω₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact congrFun hb m
        have hqu_ω₀ : queryUp Ps n ω₀ = qu := by
          ext ⟨m, hm⟩
          have hm_ne : m ≠ n := (Ps.mem_upstreamNeighbors_iff.mp hm).1.ne'
          rw [queryUp_apply]
          dsimp only [ω₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne]
          simp only [hm, ↓reduceDIte]
          have hadd2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
          rw [add_assoc, hadd2, add_zero]
        have hq_ω₀ : query Ps n ω₀ = q :=
          (query_eq_iff_queryDown_eq_and_queryUp_eq Ps n ω₀ q).mpr ⟨hqd_ω₀, hqu_ω₀⟩
        have hqu_apply : ∀ m : ↥(Ps.upstreamNeighbors n),
            qu m = q ⟨m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
              (Ps.mem_upstreamNeighbors_iff.mp m.2).1⟩ := fun m ↦ by
          have hm_not : ¬ Ps.partIdx n < Ps.partIdx m.1 :=
            not_lt_of_gt (Ps.mem_upstreamNeighbors_iff.mp m.2).2
          have h1 := congrFun hq_ω₀ ⟨m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
            (Ps.mem_upstreamNeighbors_iff.mp m.2).1⟩
          have h2 := congrFun hqu_ω₀ m
          rw [query_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm_not] at h1
          rw [queryUp_apply] at h2
          exact h2.symm.trans h1
        rw [hmul e₀, mul_comm (upQueryCondProb Ps p n e₀ qu), hsup_eq]
        congr 1
        by_cases hm₀_up : m₀.1 ∈ Ps.upstreamNeighbors n
        · let m₀' : ↥(Ps.upstreamNeighbors n) := ⟨m₀.1, hm₀_up⟩
          have hm₀_bit : qu m₀' = 1 := (hqu_apply m₀').trans hm₀_q
          have hqu_ne0 : qu ≠ 0 := by
            intro h0
            have hm₀_eq : (0 : ZMod 2) = 1 := (congrFun h0 m₀').symm.trans hm₀_bit
            exact absurd hm₀_eq (by decide)
          have hpos_w := one_le_hammingNorm_of_apply_eq_one hm₀_bit
          have hle_U := hammingNorm_le_upstreamDeg Ps n qu
          have hflip := hammingNorm_add_single_one Ps n m₀' qu
          rw [hm₀_bit] at hflip
          simp only [↓reduceIte] at hflip
          rw [sup'_upQueryCondProb_of_ne_zero Ps hE hp hqu_ne0,
            upQueryCondProb_of_eq_upstreamEdge Ps p n m₀' rfl qu, hitUpProb_def, hflip,
            show Ps.upstreamDeg n - (hammingNorm qu - 1) =
              Ps.upstreamDeg n + 1 - hammingNorm qu by omega]
        · have hqu_eq0 : qu = 0 := by
            ext m
            by_contra hnz
            let m_n : ↥((completeGraph V).neighborFinset n) :=
              ⟨m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
                (Ps.mem_upstreamNeighbors_iff.mp m.2).1⟩
            have hm_up : N - s.val ≤ offset m_n.1 := (hup_iff s m_n).mp m.2
            have hm0_not_up : ¬ N - s.val ≤ offset m₀.1 := mt (hup_iff s m₀).mpr hm₀_up
            have hqmn : q m_n ≠ 0 := by
              rw [← hqu_apply m]
              exact hnz
            have hle := hmax_off m_n hqmn
            omega
          have he₀_not : (e₀ : Sym2 V) ∉ Ps.upstreamEdges n := by
            intro hmem
            obtain ⟨m, hm_up, hm_eq⟩ := Ps.mem_upstreamEdges_iff.mp hmem
            have hm_eq' : s(m₀.1, n) = s(m, n) := hm_eq.symm
            rcases Sym2.eq_iff.mp hm_eq' with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hm₀_up (h1 ▸ hm_up)
            · exact hm₀_ne h1
          have hU_lt : Ps.upstreamDeg n < (completeGraph V).edgeFinset.card := hU_lt_fn Ps
          rw [hqu_eq0, sup'_upQueryCondProb_zero_of_lt Ps hE hp hU_lt,
            upQueryCondProb_of_not_mem_upstreamEdges Ps p n he₀_not 0, noHitUpProb_def,
            hammingNorm_zero, Nat.sub_zero, pow_zero, mul_one]
  choose eStar heStar using hcommon
  have hge_avg :
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val ≤
        ∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
          Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
            if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) = 0 then 0
            else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
              (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) := by
    calc (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val
        = (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
            ∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
              Finset.univ.sup' Finset.univ_nonempty fun e : ↥(completeGraph V).edgeFinset ↦
                (protocolMeasure (completeGraph V) p).real
                  {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
                  ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sum_sup'_shiftPartition hN2 P hp01 n s, maxLeakage_completeGraph_eq_polySum hN P hp s,
            Real.rpow_logb (by norm_num) (by norm_num)
              (maxLeakagePolySum_pos (by linarith [hp.1]) _)]
      _ = ∑ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
            (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
              (protocolMeasure (completeGraph V) p).real
                {ω | ω.desiredEdge = eStar q ∧
                  query (shiftPartition P (rOfPos P n s)) n ω = q} /
                ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          exact Finset.sum_congr rfl fun s _ ↦ (heStar q s).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          have hpos_e : (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {eStar q}) ≠ 0 := by
            rw [shiftDesiredEdge_prob hN2 hp01 (eStar q)]
            exact inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
          rw [← condProb_shiftQuery_eq_avg hN2 P hp01 n (eStar q) q]
          have hmem := Finset.le_sup' (fun e : ↥(completeGraph V).edgeFinset ↦
            if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) = 0 then 0
            else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
              (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e})) (Finset.mem_univ (eStar q))
          rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hpos_e] at hmem
  have havg_pos : 0 < (Fintype.card V : ℝ)⁻¹ *
      ∑ s : Fin (Fintype.card V), maxLeakagePolySum p s.val := by
    refine mul_pos hNpos (Finset.sum_pos (fun s _ ↦
      maxLeakagePolySum_pos (by linarith [hp.1]) _) Finset.univ_nonempty)
  rw [shiftMaxLeakage_def, InformationTheory.maximalLeakageRV_def,
    InformationTheory.maximalLeakageRVSum_eq_sum_sup', ← Real.logb]
  exact Real.logb_le_logb_of_le (by norm_num) havg_pos hge_avg

/-- Boundary behavior for $K_2$ (`Fintype.card V = 2`): since $K_2$ has only one edge, $\theta$ is
deterministic and both `shiftMaxLeakage` and `shiftMILeakage` vanish identically on $[0, 1]$. -/
theorem shiftMaxLeakage_card_two (hN : Fintype.card V = 2)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    shiftMaxLeakage P p n = 0 := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hN2 : 2 ≤ Fintype.card V := by omega
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN2 hp
  have hcard1 : Fintype.card ↥(completeGraph V).edgeFinset = 1 := by
    rw [Fintype.card_coe, card_edgeFinset_completeGraph, hN]
  have hsub : Subsingleton ↥(completeGraph V).edgeFinset := Fintype.card_le_one_iff_subsingleton.mp
    hcard1.le
  obtain ⟨e₀⟩ := Finset.Nonempty.to_subtype (edgeFinset_nonempty_completeGraph hN2)
  have hconst : (shiftDesiredEdge : ShiftOutcome V → ↥(completeGraph V).edgeFinset) = fun _ ↦ e₀ :=
    funext fun _ ↦ Subsingleton.elim _ _
  have hind :
      (shiftDesiredEdge : ShiftOutcome V → ↥(completeGraph V).edgeFinset) ⟂ᵢ[shiftMeasure V p]
        shiftQuery P n := by
    rw [hconst]
    exact indepFun_const_left e₀ (shiftQuery P n)
  have hml : InformationTheory.maximalLeakageRV shiftDesiredEdge (shiftQuery P n)
      (shiftMeasure V p) = 0 :=
    InformationTheory.maximalLeakageRV_eq_zero_of_indepFun
      Measurable.of_discrete Measurable.of_discrete hind
  rw [shiftMaxLeakage_def, hml, zero_div]

/-- Fair-coin boundary for Protocol 2 (`p = 1 / 2`): every server has zero maximal leakage
for every $N \ge 2$. -/
theorem shiftMaxLeakage_half (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) (n : V) :
    shiftMaxLeakage P (1 / 2) n = 0 := by
  rcases eq_or_lt_of_le hN with h2 | h3
  · exact shiftMaxLeakage_card_two h2.symm P (by norm_num) n
  · rw [shiftMaxLeakage_eq_bound h3 P (by norm_num) n]
    simp_rw [maxLeakagePolySum_half]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.logb_one]

end CyclicShiftMaxLeakage

end Papers.arxiv_2607_21014
