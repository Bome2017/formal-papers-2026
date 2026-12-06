module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.IrreduciblePageRank
public import Papers.arxiv_2605_00532.QuasiStationaryDoob
public import PaperLib.Combinatorics.Digraph.Components

/-!
# General Reducible Policy Evaluation Decomposition via PageRank

Formalization of Section 3.3 (`conference_final.tex`, `arXiv:2605.00532v2`) of
Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and
Policy Evaluation*:
- Communicating-class decomposition along `P.supportDigraph.SCC`, topological transient-first
  block upper-triangular ordering (Equation (10)), stochasticity/irreducibility of sink blocks,
  and strict substochasticity / `perronRoot < 1` / zero-self-loop singleton dichotomy for transient
  blocks.
- Effective downstream-coupled reward `effectiveReward`, classwise Poisson decomposition
  (Remark 2, Equation (11)), and downstream dependency locality.
- General PageRank representation theorem (Theorem 3) including the discount factor `γ` on
  downstream terms and handling the zero-self-loop transient singleton case, plus specializations to
  `0 ≤ r` and `FiniteMDP` (`0 < r`).
- Concrete `Fin 2` witnesses for downstream coupling and zero-self-loop transient singletons.
-/

public section

namespace Papers.arxiv_2605_00532

open Matrix Digraph Relation

/-! ### 1. Communicating-class block structure (Equation (10),
`conference_final.tex:617–639`) -/

section CommunicatingClasses

section OrderHelpers

variable {S : Type*}

/-- Every positive transition entry `0 < P s t` enforces `toSCC s ≤ toSCC t` in the support
digraph. -/
theorem toSCC_le_of_pos (P : Matrix S S ℝ) {s t : S} (hst : 0 < P s t) :
    P.supportDigraph.toSCC s ≤ P.supportDigraph.toSCC t :=
  Digraph.toSCC_le_of_adj ((P.supportDigraph_adj s t).mpr hst)

/-- For nonnegative `P`, any positive transition leaving `C` enters a strictly larger SCC
`C < P.supportDigraph.toSCC t`. -/
theorem lt_toSCC_of_mem_of_notMem {P : Matrix S S ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    {C : P.supportDigraph.SCC} {s t : S} (hs : s ∈ C.carrier) (ht : t ∉ C.carrier)
    (hst : P s t ≠ 0) : C < P.supportDigraph.toSCC t := by
  have hpos : 0 < P s t := lt_of_le_of_ne (hP_nn s t) (Ne.symm hst)
  have hle : C ≤ P.supportDigraph.toSCC t :=
    (Digraph.SCC.mem_carrier.mp hs) ▸ toSCC_le_of_pos P hpos
  refine lt_of_le_of_ne hle fun heq ↦ ht ?_
  exact Digraph.SCC.mem_carrier.mpr heq.symm

/-- On a recurrent (sink) class `C.IsSink`, no positive-probability transition leaves `C`. -/
theorem eq_zero_of_isSink_of_mem_of_notMem {P : Matrix S S ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    {C : P.supportDigraph.SCC} (hC : C.IsSink) {s t : S} (hs : s ∈ C.carrier)
    (ht : t ∉ C.carrier) : P s t = 0 := by
  by_contra hne
  exact ht (hC.mem_carrier_of_adj hs ((P.supportDigraph_adj s t).mpr
    (lt_of_le_of_ne (hP_nn s t) (Ne.symm hne))))

/-- On every SCC `C`, the support digraph of `submatrixClass P C.carrier` is strongly connected. -/
theorem isStronglyConnected_supportDigraph_submatrixClass (P : Matrix S S ℝ)
    (C : P.supportDigraph.SCC) :
    (Matrix.submatrixClass P C.carrier).supportDigraph.IsStronglyConnected := by
  have hsc := Digraph.isStronglyConnected_induce_scc C
  intro i j
  induction hsc i j with
  | refl => exact .refl
  | tail _ hbc ih =>
    exact ih.tail (((Matrix.submatrixClass P C.carrier).supportDigraph_adj _ _).mpr
      ((P.supportDigraph_adj _ _).mp (Digraph.induce_adj.mp hbc)))

end OrderHelpers

private lemma sum_finset_eq_sum_carrier {S : Type*} [Fintype S] {D : Digraph S} {C : D.SCC}
    [Fintype C.carrier] (f : S → ℝ) :
    ∑ t ∈ C.finset, f t = ∑ t : C.carrier, f t.1 := by
  calc ∑ t ∈ C.finset, f t
      = ∑ t ∈ (Finset.univ : Finset C.carrier).map ⟨Subtype.val, Subtype.coe_injective⟩, f t := by
        congr 1; ext x; simp
    _ = ∑ t : C.carrier, f t.1 := by rw [Finset.sum_map]; rfl

section FiniteBlocks

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- On any sink SCC `C.IsSink`, the principal submatrix `submatrixClass P C.carrier` is
row-stochastic. -/
theorem submatrixClass_mem_rowStochastic_of_isSink {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {C : P.supportDigraph.SCC} (hC : C.IsSink)
    [Fintype C.carrier] :
    Matrix.submatrixClass P C.carrier ∈ Matrix.rowStochastic ℝ C.carrier := by
  have hnn : ∀ i j, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ hnn i.1 j.1, fun i ↦ ?_⟩
  simp_rw [Matrix.submatrixClass_apply]
  rw [← sum_finset_eq_sum_carrier (fun t ↦ P i.1 t)]
  have hzero : ∀ t ∈ Finset.univ, t ∉ C.finset → P i.1 t = 0 := fun t _ ht ↦ by
    apply eq_zero_of_isSink_of_mem_of_notMem hnn hC i.2
    simpa [Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier] using ht
  rw [Finset.sum_subset (Finset.subset_univ C.finset) hzero]
  exact Matrix.sum_row_of_mem_rowStochastic hP i.1

/-- On any sink SCC `C.IsSink`, the principal submatrix `submatrixClass P C.carrier` is irreducible
(even when `C` is a singleton, since `P s s = 1 > 0`). -/
theorem submatrixClass_isIrreducible_of_isSink {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {C : P.supportDigraph.SCC} (hC : C.IsSink) :
    (Matrix.submatrixClass P C.carrier).IsIrreducible := by
  classical
  have _ : Fintype C.carrier := Fintype.ofFinite _
  have hsto := submatrixClass_mem_rowStochastic_of_isSink hP hC
  rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos
    (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hsto)]
  refine ⟨isStronglyConnected_supportDigraph_submatrixClass P C, fun i ↦ ?_⟩
  have hsum : ∑ j : C.carrier, Matrix.submatrixClass P C.carrier i j = 1 :=
    Matrix.sum_row_of_mem_rowStochastic hsto i
  by_contra hnone; push Not at hnone
  have hle : ∑ j : C.carrier, Matrix.submatrixClass P C.carrier i j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hnone j
  linarith

/-- On any transient SCC `¬ C.IsSink`, `submatrixClass P C.carrier` is strictly row-substochastic
with `Matrix.perronRoot < 1`. -/
theorem submatrixClass_transient_substochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {C : P.supportDigraph.SCC} (hC : ¬ C.IsSink)
    [Fintype C.carrier] :
    (Matrix.submatrixClass P C.carrier).IsStrictlyRowSubstochastic ∧
      Matrix.perronRoot (Matrix.submatrixClass P C.carrier) < 1 := by
  have hsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hP
  have hq_sub := hsub.submatrixClass C.carrier
  rw [Digraph.SCC.isSink_iff_forall_adj] at hC
  push Not at hC
  obtain ⟨u, hu, v, huv, hv⟩ := hC
  have hpos : 0 < P u v := (P.supportDigraph_adj u v).mp huv
  have hv_not : v ∉ C.finset := by
    simpa [Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier] using hv
  have hrow_lt : ∑ j : C.carrier, Matrix.submatrixClass P C.carrier ⟨u, hu⟩ j < 1 := by
    simp_rw [Matrix.submatrixClass_apply]
    rw [← sum_finset_eq_sum_carrier (fun t ↦ P u t)]
    have hsplit : P u v + ∑ t ∈ C.finset, P u t ≤ ∑ t : S, P u t := by
      rw [← Finset.sum_insert hv_not]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun t _ _ ↦ hsub.nonneg u t
    have hsum1 := Matrix.sum_row_of_mem_rowStochastic hP u
    linarith
  have hreach : ∀ i ∈ C.carrier, ∃ j ∉ C.carrier, ReflTransGen P.supportDigraph.Adj i j :=
    fun i hi ↦ ⟨v, hv, (Digraph.SCC.reflTransGen_of_mem_carrier hi hu).tail huv⟩
  exact ⟨⟨hq_sub, ⟨u, hu⟩, hrow_lt⟩,
    Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub C.carrier hreach⟩

omit [Fintype S] [DecidableEq S] in
/-- Structural dichotomy for transient blocks `¬ C.IsSink`: either `Q_C := submatrixClass P
C.carrier` is irreducible, or `C.carrier` is a singleton with zero self-loop (`Q_C = 0` and
`perronRoot Q_C = 0`). -/
theorem submatrixClass_transient_dichotomy (P : Matrix S S ℝ)
    (hP_nn : ∀ i j, 0 ≤ P i j) (C : P.supportDigraph.SCC) [Fintype C.carrier] :
    (Matrix.submatrixClass P C.carrier).IsIrreducible ∨
      (Subsingleton C.carrier ∧ Matrix.submatrixClass P C.carrier = 0 ∧
        Matrix.perronRoot (Matrix.submatrixClass P C.carrier) = 0 ∧
        ¬ (Matrix.submatrixClass P C.carrier).IsIrreducible) := by
  classical
  have _ : Nonempty C.carrier := C.carrier_nonempty.to_subtype
  let Q := Matrix.submatrixClass P C.carrier
  have hQ_nn : ∀ i j : C.carrier, 0 ≤ Q i j := fun i j ↦ hP_nn i.1 j.1
  by_cases hnt : Nontrivial C.carrier
  · left
    rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hQ_nn]
    exact isStronglyConnected_supportDigraph_submatrixClass P C
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hdiag : ∃ s : C.carrier, 0 < Q s s
    · left
      rw [Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hQ_nn]
      refine ⟨isStronglyConnected_supportDigraph_submatrixClass P C, fun i ↦ ?_⟩
      obtain ⟨s, hs⟩ := hdiag
      exact ⟨s, by rwa [Subsingleton.elim i s]⟩
    · push Not at hdiag
      have hQ0 : Q = 0 := by
        ext i j; rw [Subsingleton.elim j i, Matrix.zero_apply]
        exact le_antisymm (hdiag i) (hQ_nn i i)
      have hnot : ¬ Q.IsIrreducible := by
        intro hirr; obtain ⟨s⟩ := C.carrier_nonempty.to_subtype
        obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hQ_nn).mp hirr s s
        rw [hQ0, zero_pow (Nat.ne_of_gt ‹0 < k›), Matrix.zero_apply] at hk
        exact (lt_irrefl 0) hk
      have hρ0 : Matrix.perronRoot Q = 0 := by
        rw [hQ0]
        refine le_antisymm ?_ (Matrix.perronRoot_nonneg 0)
        refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
        have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (ι := C.carrier)
          (A := 0) (fun _ _ ↦ le_rfl) Nat.one_pos (M := θ) fun _ ↦ by
          simp [pow_one, hθ]
        exact (by simpa using hlt.le)
      exact Or.inr ⟨hnt, hQ0, hρ0, hnot⟩

omit [Fintype S] [DecidableEq S] in
/-- **Canonical block upper-triangular SCC ordering (Equation (10))**: there exists a
bijection `e : P.supportDigraph.SCC ≃ Fin (Nat.card P.supportDigraph.SCC)` placing all transient
classes before all recurrent (sink) classes, with `P s t = 0` whenever
`e (toSCC t) < e (toSCC s)` (upper block-triangularity) or `toSCC s ≠ toSCC t` with
`(toSCC s).IsSink` (recurrent diagonal blocks). -/
theorem exists_scc_block_upper_triangular_order [Finite S] (P : Matrix S S ℝ)
    (hP_nn : ∀ i j, 0 ≤ P i j) :
    ∃ e : P.supportDigraph.SCC ≃ Fin (Nat.card P.supportDigraph.SCC),
      (∀ C : P.supportDigraph.SCC,
        (e C : ℕ) < Nat.card P.supportDigraph.SCC -
          Nat.card {C' : P.supportDigraph.SCC // C'.IsSink} ↔ ¬ C.IsSink) ∧
      (∀ ⦃T R : P.supportDigraph.SCC⦄, ¬ T.IsSink → R.IsSink → e T < e R) ∧
      (∀ ⦃C₁ C₂ : P.supportDigraph.SCC⦄, C₁ < C₂ → e C₁ < e C₂) ∧
      (∀ ⦃s t : S⦄, e (P.supportDigraph.toSCC t) < e (P.supportDigraph.toSCC s) → P s t = 0) ∧
      (∀ ⦃s t : S⦄, (P.supportDigraph.toSCC s).IsSink →
        P.supportDigraph.toSCC s ≠ P.supportDigraph.toSCC t → P s t = 0) := by
  classical
  obtain ⟨e₀, he₀_sink, he₀_sep, he₀_lt, _⟩ :=
    Digraph.exists_scc_order_sinks_first (D := P.supportDigraph)
  let N : ℕ := Nat.card P.supportDigraph.SCC
  let L : ℕ := Nat.card {C' : P.supportDigraph.SCC // C'.IsSink}
  have _ : Fintype P.supportDigraph.SCC := Fintype.ofFinite _
  have hL_le : L ≤ N := by
    dsimp only [L, N]; rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  let e : P.supportDigraph.SCC ≃ Fin N :=
    ⟨fun C ↦ (e₀ C).rev, fun k ↦ e₀.symm k.rev, fun C ↦ by simp, fun k ↦ by simp⟩
  have hrev : ∀ a b : Fin N, a < b → b.rev < a.rev := fun a b hab ↦ by
    simp only [Fin.lt_def, Fin.val_rev]; have ha := a.isLt; have hb := b.isLt; omega
  have he_lt : ∀ ⦃C₁ C₂ : P.supportDigraph.SCC⦄, C₁ < C₂ → e C₁ < e C₂ :=
    fun C₁ C₂ hlt ↦ hrev (e₀ C₂) (e₀ C₁) (he₀_lt hlt)
  have he_le : ∀ ⦃C₁ C₂ : P.supportDigraph.SCC⦄, C₁ ≤ C₂ → e C₁ ≤ e C₂ := fun C₁ C₂ hle ↦ by
    rcases hle.eq_or_lt with rfl | hlt; exacts [le_rfl, (he_lt hlt).le]
  refine ⟨e, fun C ↦ ?_, fun T R hT hR ↦ hrev (e₀ R) (e₀ T) (he₀_sep hR hT), he_lt,
    fun s t hlt ↦ ?_, fun s t hs hne ↦ ?_⟩
  · have hlt_iff := he₀_sink C
    have hltN : (e₀ C : ℕ) < N := (e₀ C).isLt
    change ((e₀ C).rev : ℕ) < N - L ↔ ¬ C.IsSink
    rw [Fin.val_rev, ← hlt_iff]; omega
  · by_contra hne
    have hle : P.supportDigraph.toSCC s ≤ P.supportDigraph.toSCC t :=
      toSCC_le_of_pos P (lt_of_le_of_ne (hP_nn s t) (Ne.symm hne))
    exact hlt.not_ge (he_le hle)
  · apply eq_zero_of_isSink_of_mem_of_notMem hP_nn hs (Digraph.SCC.mem_carrier_self _ s)
    intro ht
    exact hne (Digraph.SCC.mem_carrier.mp ht).symm

end FiniteBlocks

end CommunicatingClasses

/-! ### 2. Classwise Bellman / Poisson decomposition (Remark 2) -/

section EffectiveReward

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Effective reward on a communicating class `C : P.supportDigraph.SCC`, adding the discounted
downstream transition contribution `γ * ∑_{t ∉ C} P(s, t) v(t)` (Equation (11)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def effectiveReward (P : Matrix S S ℝ) (γ : ℝ) (r v : S → ℝ)
    (C : P.supportDigraph.SCC) (s : C.carrier) : ℝ :=
  r s.1 + γ * ∑ t ∈ Finset.univ \ C.finset, P s.1 t * v t

/-- Definitional formula for `effectiveReward`. -/
theorem effectiveReward_def (P : Matrix S S ℝ) (γ : ℝ) (r v : S → ℝ)
    (C : P.supportDigraph.SCC) :
    effectiveReward P γ r v C =
      fun s : C.carrier ↦ r s.1 + γ * ∑ t ∈ Finset.univ \ C.finset, P s.1 t * v t := rfl

/-- Pointwise evaluation of `effectiveReward`. -/
@[simp, grind =]
theorem effectiveReward_apply (P : Matrix S S ℝ) (γ : ℝ) (r v : S → ℝ)
    (C : P.supportDigraph.SCC) (s : C.carrier) :
    effectiveReward P γ r v C s =
      r s.1 + γ * ∑ t ∈ Finset.univ \ C.finset, P s.1 t * v t := rfl

/-- Grouping the downstream sum of `effectiveReward` over strictly larger SCCs `C < C'`. -/
theorem effectiveReward_eq_sum_scc {P : Matrix S S ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (γ : ℝ)
    (r v : S → ℝ) (C : P.supportDigraph.SCC) [Fintype P.supportDigraph.SCC]
    [DecidablePred (C < ·)] (s : C.carrier) :
    effectiveReward P γ r v C s =
      r s.1 + γ * ∑ C' ∈ Finset.univ.filter (fun C' : P.supportDigraph.SCC ↦ C < C'),
        ∑ t ∈ C'.finset, P s.1 t * v t := by
  let F : Finset P.supportDigraph.SCC := Finset.univ.filter (C < ·)
  have hbi : ∑ C' ∈ F, ∑ t ∈ C'.finset, P s.1 t * v t =
      ∑ t ∈ F.biUnion Digraph.SCC.finset, P s.1 t * v t := by
    symm; exact Finset.sum_biUnion fun C₁ _ C₂ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne
  have hsub : F.biUnion Digraph.SCC.finset ⊆ Finset.univ \ C.finset := by
    intro t ht
    rw [Finset.mem_biUnion] at ht; obtain ⟨C', hC'F, htC'⟩ := ht
    have hlt : C < C' := (Finset.mem_filter.mp hC'F).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ t, fun htC ↦ hlt.ne ?_⟩
    exact (Digraph.SCC.mem_finset.mp htC).symm.trans (Digraph.SCC.mem_finset.mp htC')
  have hzero : ∀ t ∈ Finset.univ \ C.finset, t ∉ F.biUnion Digraph.SCC.finset →
      P s.1 t * v t = 0 := by
    intro t ht_diff ht_bi
    by_cases hPst : P s.1 t = 0
    · simp [hPst]
    · exfalso; apply ht_bi; rw [Finset.mem_biUnion]
      refine ⟨P.supportDigraph.toSCC t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Digraph.SCC.mem_finset.mpr rfl⟩
      apply lt_toSCC_of_mem_of_notMem hP_nn s.2 _ hPst
      intro hmem; exact (Finset.mem_sdiff.mp ht_diff).2 (Digraph.SCC.mem_finset.mpr hmem)
  rw [effectiveReward_apply, hbi, Finset.sum_subset hsub hzero]

/-- **Remark 2 dependency locality**: `effectiveReward P γ r v C`
depends only on `r|_C` and the restrictions of `v` to strictly downstream SCCs `C < C'`. -/
theorem effectiveReward_congr_downstream {P : Matrix S S ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (γ : ℝ)
    (r₁ r₂ v₁ v₂ : S → ℝ) (C : P.supportDigraph.SCC)
    (hr : ∀ s ∈ C.carrier, r₁ s = r₂ s)
    (hv : ∀ C' : P.supportDigraph.SCC, C < C' → ∀ t ∈ C'.carrier, v₁ t = v₂ t) :
    effectiveReward P γ r₁ v₁ C = effectiveReward P γ r₂ v₂ C := by
  classical
  have _ : Fintype P.supportDigraph.SCC := Fintype.ofFinite _
  ext s
  rw [effectiveReward_eq_sum_scc hP_nn, effectiveReward_eq_sum_scc hP_nn, hr s.1 s.2]
  congr 2; refine Finset.sum_congr rfl fun C' hC' ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : C < C' := (Finset.mem_filter.mp hC').2
  have htC' : t ∈ C'.carrier := by
    rw [← Digraph.SCC.coe_finset]; exact Finset.mem_coe.mpr ht
  rw [hv C' hlt t htC']

/-- On a recurrent class `C.IsSink`, `effectiveReward P γ r v C` collapses to `r` restricted to
`C`. -/
theorem effectiveReward_of_isSink {P : Matrix S S ℝ} (hP_nn : ∀ i j, 0 ≤ P i j) (γ : ℝ)
    (r v : S → ℝ) {C : P.supportDigraph.SCC} (hC : C.IsSink) (s : C.carrier) :
    effectiveReward P γ r v C s = r s.1 := by
  have hzero : ∀ t ∈ Finset.univ \ C.finset, P s.1 t * v t = 0 := fun t ht ↦ by
    have ht' : t ∉ C.carrier := by
      intro hc; exact (Finset.mem_sdiff.mp ht).2 (Digraph.SCC.mem_finset.mpr hc)
    simp [eq_zero_of_isSink_of_mem_of_notMem hP_nn hC s.2 ht']
  rw [effectiveReward_apply, Finset.sum_eq_zero hzero, mul_zero, add_zero]

/-- If `∀ s, 0 ≤ r s`, then `0 ≤ valueFunction P γ r s` for every `s : S` when `0 ≤ γ < 1`. -/
theorem valueFunction_nonneg {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : S → ℝ} (hr : ∀ s, 0 ≤ r s) (s : S) :
    0 ≤ valueFunction P γ r s := by
  let ev : (S → ℝ) →+ ℝ := ⟨⟨fun f ↦ f s, rfl⟩, fun _ _ ↦ rfl⟩
  have heval : valueFunction P γ r s = ∑' t : ℕ, γ ^ t * (P ^ t *ᵥ r) s :=
    ((hasSum_valueFunction hP hγ0 hγ1 r).map ev (continuous_apply s)).tsum_eq.symm
  rw [heval]
  refine tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0 t) ?_
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (pow_apply_nonneg (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP) t s x) (hr x)

/-- If `∀ s, 0 ≤ r s` and `0 ≤ γ < 1`, then `effectiveReward P γ r (valueFunction P γ r) C s ≥ 0`
everywhere, and `> 0` whenever `r s.1 > 0`. -/
theorem effectiveReward_nonneg_of_nonneg {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {r : S → ℝ} (hr : ∀ s, 0 ≤ r s)
    (C : P.supportDigraph.SCC) (s : C.carrier) :
    0 ≤ effectiveReward P γ r (valueFunction P γ r) C s ∧
      (0 < r s.1 → 0 < effectiveReward P γ r (valueFunction P γ r) C s) := by
  have hv_nn : ∀ t, 0 ≤ valueFunction P γ r t := valueFunction_nonneg hP hγ0 hγ1 hr
  have hsum_nn : 0 ≤ γ * ∑ t ∈ Finset.univ \ C.finset, P s.1 t * valueFunction P γ r t :=
    mul_nonneg hγ0 (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP) (hv_nn t))
  rw [effectiveReward_apply]
  exact ⟨add_nonneg (hr s.1) hsum_nn, fun hrs ↦ add_pos_of_pos_of_nonneg hrs hsum_nn⟩

/-- **Classwise Poisson equation (Equation (11), Remark 2)**: if `v` solves
the global Bellman equation `IsBellmanSolution P γ r v`, then for every SCC `C`,
`((1 - γ • submatrixClass P C.carrier) *ᵥ (v|_C)) = effectiveReward P γ r v C`. -/
theorem submatrixClass_poisson_eq_effectiveReward {P : Matrix S S ℝ} {γ : ℝ} {r v : S → ℝ}
    (hv : IsBellmanSolution P γ r v) (C : P.supportDigraph.SCC) [Fintype C.carrier] :
    ((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier) *ᵥ
        (fun s : C.carrier ↦ v s.1) =
      effectiveReward P γ r v C := by
  ext s
  have hsplit : (P *ᵥ v) s.1 =
      (Matrix.submatrixClass P C.carrier *ᵥ (fun t : C.carrier ↦ v t.1)) s +
        ∑ t ∈ Finset.univ \ C.finset, P s.1 t * v t := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sdiff (Finset.subset_univ C.finset), add_comm]
    congr 1
    exact sum_finset_eq_sum_carrier (fun t ↦ P s.1 t * v t)
  have hbell := congrFun (isBellmanSolution_iff.mp hv) s.1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit] at hbell
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, effectiveReward_apply]
  linarith

/-- On a recurrent class `C.IsSink`, `v|_C` coincides with `valueFunction (submatrixClass P
C.carrier) γ (r|_C)` independently of all other classes. -/
theorem valueFunction_restrict_isSink_eq {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) {C : P.supportDigraph.SCC} (hC : C.IsSink)
    [Fintype C.carrier] :
    (fun s : C.carrier ↦ valueFunction P γ r s.1) =
      valueFunction (Matrix.submatrixClass P C.carrier) γ (fun s : C.carrier ↦ r s.1) := by
  have hbell : IsBellmanSolution (Matrix.submatrixClass P C.carrier) γ (fun s : C.carrier ↦ r s.1)
      (fun s : C.carrier ↦ valueFunction P γ r s.1) := by
    rw [isBellmanSolution_iff_poisson]
    rw [submatrixClass_poisson_eq_effectiveReward (valueFunction_bellman hP hγ0 hγ1 r) C]
    ext s
    exact effectiveReward_of_isSink (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP) γ r _ hC s
  exact (isBellmanSolution_iff_eq_valueFunction
    (submatrixClass_mem_rowStochastic_of_isSink hP hC) hγ0 hγ1 _ _).mp hbell

/-- On a transient class `¬ C.IsSink` (`0 ≤ γ ≤ 1`, in particular `0 ≤ γ < 1`), the classwise
Poisson equation uniquely determines `v|_C = (1 - γ • Q_C)⁻¹ *ᵥ effectiveReward P γ r v C`. -/
theorem valueFunction_restrict_transient_eq {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (r : S → ℝ) {C : P.supportDigraph.SCC} (hC : ¬ C.IsSink)
    [Fintype C.carrier] {v : S → ℝ} (hv : IsBellmanSolution P γ r v) :
    (fun s : C.carrier ↦ v s.1) =
      ((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier)⁻¹ *ᵥ
        effectiveReward P γ r v C := by
  have hlam : Matrix.perronRoot (Matrix.submatrixClass P C.carrier) < 1 :=
    (submatrixClass_transient_substochastic hP hC).2
  have hdet : IsUnit
      ((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_perronRoot_lt_one hlam hγ0 hγ1)
  have hpois := submatrixClass_poisson_eq_effectiveReward hv C
  calc (fun s : C.carrier ↦ v s.1)
      = (((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier)⁻¹ *
          ((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier)) *ᵥ
            (fun s : C.carrier ↦ v s.1) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = ((1 : Matrix C.carrier C.carrier ℝ) - γ • Matrix.submatrixClass P C.carrier)⁻¹ *ᵥ
          effectiveReward P γ r v C := by
          rw [← Matrix.mulVec_mulVec, hpois]

end EffectiveReward

/-! ### 3. General PageRank decomposition (Theorem 3) -/

section GeneralDecompositionTheorem

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **General PageRank Representation Theorem (Theorem 3,
`conference_final.tex:666–696`, repaired)**: for any `P ∈ Matrix.rowStochastic ℝ S`, `0 ≤ γ < 1`,
and reward `r : S → ℝ`, `v := valueFunction P γ r` decomposes across `C : P.supportDigraph.SCC`:
1. On every recurrent class `C.IsSink`, `P_C := submatrixClass P C.carrier` is irreducible
   row-stochastic and `v|_C` reduces to `pageRankVector (timeRevMatrix P_C μ_C) γ u_C` when
   `0 ≤ r|_C` and `∃ s ∈ C, 0 < r s` (and `v|_C = 0` when `r|_C = 0`).
2. On every transient class `¬ C.IsSink`, `Q_C := submatrixClass P C.carrier` is strictly
   row-substochastic with `Matrix.perronRoot Q_C < 1`, solving
   `v|_C = (1 - γ • Q_C)⁻¹ *ᵥ eff_C` where `eff_C := effectiveReward P γ r v C` includes the
   discount factor `γ` on downstream value terms:
   - if `Q_C.IsIrreducible`, then `v|_C` reduces to `pageRankVector (timeRevDoobMatrix Q_C λ_C
     ν_C) (γ * λ_C) (rewardRestartVec eff_C ν_C)` when `0 ≤ eff_C` and `∃ s, 0 < eff_C s` (and
     `v|_C = 0` when `eff_C = 0`);
   - otherwise, `C.carrier` is a singleton with `Q_C = 0`, `perronRoot Q_C = 0`, and
     `v s.1 = eff_C s`. -/
theorem valueFunction_decomposition_pagerank {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) :
    let v := valueFunction P γ r
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], C.IsSink →
      let P_C := Matrix.submatrixClass P C.carrier
      let μ_C := stationaryDist P_C
      let Pstar_C := timeRevMatrix P_C μ_C
      P_C ∈ Matrix.rowStochastic ℝ C.carrier ∧ P_C.IsIrreducible ∧
        ((∀ s : C.carrier, 0 ≤ r s.1) → (∃ s : C.carrier, 0 < r s.1) →
          let u_C := rewardRestartVec (fun s : C.carrier ↦ r s.1) μ_C
          let w_C := pageRankVector Pstar_C γ u_C
          Matrix.IsProbVec u_C ∧ Matrix.IsProbVec w_C ∧
            ∀ s : C.carrier, v s.1 = ((∑ x : C.carrier, r x.1 * μ_C x) / (1 - γ)) *
              (w_C s / μ_C s)) ∧
        ((∀ s : C.carrier, r s.1 = 0) → ∀ s : C.carrier, v s.1 = 0)) ∧
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], ¬ C.IsSink →
      let Q_C := Matrix.submatrixClass P C.carrier
      let eff_C := effectiveReward P γ r v C
      Q_C.IsStrictlyRowSubstochastic ∧ Matrix.perronRoot Q_C < 1 ∧
        ((1 : Matrix C.carrier C.carrier ℝ) - γ • Q_C) *ᵥ (fun s : C.carrier ↦ v s.1) = eff_C ∧
        ((Q_C.IsIrreducible ∧
          ((∀ s : C.carrier, 0 ≤ eff_C s) → (∃ s : C.carrier, 0 < eff_C s) →
            let ν_C := quasiStationaryDist Q_C
            let lam_C := Matrix.perronRoot Q_C
            let Qstar_C := timeRevDoobMatrix Q_C lam_C ν_C
            let u_C := rewardRestartVec eff_C ν_C
            let w_C := pageRankVector Qstar_C (γ * lam_C) u_C
            (0 < lam_C ∧ lam_C < 1) ∧ Matrix.IsProbVec u_C ∧ Matrix.IsProbVec w_C ∧
              ∀ s : C.carrier, v s.1 = ((∑ x : C.carrier, eff_C x * ν_C x) /
                (1 - γ * lam_C)) * (w_C s / ν_C s)) ∧
          (eff_C = 0 → ∀ s : C.carrier, v s.1 = 0)) ∨
        (Subsingleton C.carrier ∧ Q_C = 0 ∧ Matrix.perronRoot Q_C = 0 ∧
          ∀ s : C.carrier, v s.1 = eff_C s))) := by
  intro v
  constructor
  · intro C _ hC P_C μ_C Pstar_C
    have hP_C : P_C ∈ Matrix.rowStochastic ℝ C.carrier :=
      submatrixClass_mem_rowStochastic_of_isSink hP hC
    have hirr_C : P_C.IsIrreducible := submatrixClass_isIrreducible_of_isSink hP hC
    have hv_C : (fun s : C.carrier ↦ v s.1) = valueFunction P_C γ (fun s : C.carrier ↦ r s.1) :=
      valueFunction_restrict_isSink_eq hP hγ0 hγ1 r hC
    refine ⟨hP_C, hirr_C, fun hr_nn hr_ne ↦ ?_, fun hr0 s ↦ ?_⟩
    · have _ : Nonempty C.carrier := C.carrier_nonempty.to_subtype
      dsimp only [μ_C, Pstar_C]
      have hth1 := valueFunction_eq_pageRankVector hP_C hirr_C hγ0 hγ1 hr_nn hr_ne
      refine ⟨hth1.1, hth1.2.1, fun s ↦ ?_⟩
      rw [congrFun hv_C s]; exact hth1.2.2 s
    · rw [congrFun hv_C s, show (fun x : C.carrier ↦ r x.1) = 0 from funext hr0,
        valueFunction_zero, Pi.zero_apply]
  · intro C _ hC Q_C eff_C
    have ⟨hQ_strict, hQ_lam⟩ := submatrixClass_transient_substochastic hP hC
    have hpois : ((1 : Matrix C.carrier C.carrier ℝ) - γ • Q_C) *ᵥ (fun s : C.carrier ↦ v s.1) =
        eff_C := submatrixClass_poisson_eq_effectiveReward (valueFunction_bellman hP hγ0 hγ1 r) C
    have hv_inv : (fun s : C.carrier ↦ v s.1) =
        ((1 : Matrix C.carrier C.carrier ℝ) - γ • Q_C)⁻¹ *ᵥ eff_C :=
      valueFunction_restrict_transient_eq hP hγ0 hγ1.le r hC (valueFunction_bellman hP hγ0 hγ1 r)
    refine ⟨hQ_strict, hQ_lam, hpois, ?_⟩
    rcases submatrixClass_transient_dichotomy P (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP)
      C with hQ_irr | ⟨hsub, hQ0, hρ0, _⟩
    · left
      refine ⟨hQ_irr, fun heff_nn heff_ne ↦ ?_, fun heff0 s ↦ ?_⟩
      · have _ : Nonempty C.carrier := C.carrier_nonempty.to_subtype
        have hγlam_lt : γ * Matrix.perronRoot Q_C < 1 :=
          (mul_le_mul_of_nonneg_right hγ1.le (Matrix.perronRoot_nonneg Q_C)).trans_lt
            (by simpa only [one_mul] using hQ_lam)
        have htr := transPoisson_eq_pageRankVector hQ_strict.isRowSubstochastic hQ_irr
          hγ0 hγ1.le hγlam_lt heff_nn heff_ne
        refine ⟨⟨htr.1.1, hQ_lam⟩, htr.2.2.1, htr.2.2.2.1, fun s ↦ ?_⟩
        have hs := htr.2.2.2.2.1 s
        rwa [← congrFun hv_inv s] at hs
      · have hz := (transPoisson_zero hQ_lam hγ0 hγ1.le).1
        rw [congrFun hv_inv s, heff0, hz, Pi.zero_apply]
    · right
      refine ⟨hsub, hQ0, hρ0, fun s ↦ ?_⟩
      have h1 : (1 : Matrix C.carrier C.carrier ℝ) - γ • Q_C = 1 := by
        dsimp only [Q_C]; rw [hQ0, smul_zero, sub_zero]
      have hs := congrFun hpois s
      rwa [h1, Matrix.one_mulVec] at hs

/-- Nonnegative-reward specialization of `valueFunction_decomposition_pagerank`: when
`∀ s, 0 ≤ r s`, every `effectiveReward P γ r v C` is automatically nonnegative (`0 ≤ eff_C`), and
strictly positive if `∀ s, 0 < r s`. -/
theorem valueFunction_decomposition_pagerank_of_nonneg {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {r : S → ℝ} (hr_nn : ∀ s, 0 ≤ r s) :
    let v := valueFunction P γ r
    (∀ C : P.supportDigraph.SCC, ∀ s : C.carrier, 0 ≤ effectiveReward P γ r v C s) ∧
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], C.IsSink →
      let P_C := Matrix.submatrixClass P C.carrier
      let μ_C := stationaryDist P_C
      let Pstar_C := timeRevMatrix P_C μ_C
      ((∃ s : C.carrier, 0 < r s.1) →
        let u_C := rewardRestartVec (fun s : C.carrier ↦ r s.1) μ_C
        let w_C := pageRankVector Pstar_C γ u_C
        Matrix.IsProbVec u_C ∧ Matrix.IsProbVec w_C ∧
          ∀ s : C.carrier, v s.1 = ((∑ x : C.carrier, r x.1 * μ_C x) / (1 - γ)) *
            (w_C s / μ_C s)) ∧
      ((∀ s : C.carrier, r s.1 = 0) → ∀ s : C.carrier, v s.1 = 0)) ∧
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], ¬ C.IsSink →
      let Q_C := Matrix.submatrixClass P C.carrier
      let eff_C := effectiveReward P γ r v C
      ((Q_C.IsIrreducible ∧
        ((∃ s : C.carrier, 0 < eff_C s) →
          let w_C := pageRankVector
            (timeRevDoobMatrix Q_C (Matrix.perronRoot Q_C) (quasiStationaryDist Q_C))
            (γ * Matrix.perronRoot Q_C) (rewardRestartVec eff_C (quasiStationaryDist Q_C))
          Matrix.IsProbVec (rewardRestartVec eff_C (quasiStationaryDist Q_C)) ∧
            Matrix.IsProbVec w_C ∧
            ∀ s : C.carrier, v s.1 =
              ((∑ x : C.carrier, eff_C x * quasiStationaryDist Q_C x) /
                (1 - γ * Matrix.perronRoot Q_C)) * (w_C s / quasiStationaryDist Q_C s)) ∧
        (eff_C = 0 → ∀ s : C.carrier, v s.1 = 0)) ∨
      (Subsingleton C.carrier ∧ Q_C = 0 ∧ Matrix.perronRoot Q_C = 0 ∧
        ∀ s : C.carrier, v s.1 = eff_C s))) := by
  intro v
  have hdec := valueFunction_decomposition_pagerank hP hγ0 hγ1 r
  have heff_nn : ∀ C : P.supportDigraph.SCC, ∀ s : C.carrier,
      0 ≤ effectiveReward P γ r v C s := fun C s ↦
    (effectiveReward_nonneg_of_nonneg hP hγ0 hγ1 hr_nn C s).1
  refine ⟨heff_nn, fun C _ hC ↦ ?_, fun C _ hC ↦ ?_⟩
  · have hc := (hdec.1 C hC).2.2
    exact ⟨hc.1 (fun s ↦ hr_nn s.1), hc.2⟩
  · rcases (hdec.2 C hC).2.2.2 with ⟨hQ_irr, hpos, hzero⟩ | hsing
    · exact Or.inl ⟨hQ_irr, fun hne ↦ (hpos (heff_nn C) hne).2, hzero⟩
    · exact Or.inr hsing

/-- Specialization of Theorem 3 to `FiniteMDP M π γ` under strictly positive rewards
`∀ s, 0 < M.inducedReward π s` (where zero-reward exceptions never occur). -/
theorem mdpValueFunction_decomposition_pagerank {A : Type*} [Fintype A]
    (M : FiniteMDP S A) (π : S → A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr_pos : ∀ s, 0 < M.inducedReward π s) :
    let P := M.inducedTransition π
    let r := M.inducedReward π
    let v := mdpValueFunction M π γ
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], C.IsSink →
      let P_C := Matrix.submatrixClass P C.carrier
      let μ_C := stationaryDist P_C
      let Pstar_C := timeRevMatrix P_C μ_C
      let u_C := rewardRestartVec (fun s : C.carrier ↦ r s.1) μ_C
      let w_C := pageRankVector Pstar_C γ u_C
      P_C ∈ Matrix.rowStochastic ℝ C.carrier ∧ P_C.IsIrreducible ∧
        Matrix.IsProbVec u_C ∧ Matrix.IsProbVec w_C ∧
        ∀ s : C.carrier, v s.1 = ((∑ x : C.carrier, r x.1 * μ_C x) / (1 - γ)) *
          (w_C s / μ_C s)) ∧
    (∀ (C : P.supportDigraph.SCC) [Fintype C.carrier], ¬ C.IsSink →
      let Q_C := Matrix.submatrixClass P C.carrier
      let eff_C := effectiveReward P γ r v C
      Q_C.IsStrictlyRowSubstochastic ∧ Matrix.perronRoot Q_C < 1 ∧
        ((Q_C.IsIrreducible ∧
          let w_C := pageRankVector
            (timeRevDoobMatrix Q_C (Matrix.perronRoot Q_C) (quasiStationaryDist Q_C))
            (γ * Matrix.perronRoot Q_C) (rewardRestartVec eff_C (quasiStationaryDist Q_C))
          (0 < Matrix.perronRoot Q_C ∧ Matrix.perronRoot Q_C < 1) ∧
            Matrix.IsProbVec (rewardRestartVec eff_C (quasiStationaryDist Q_C)) ∧
            Matrix.IsProbVec w_C ∧
            ∀ s : C.carrier, v s.1 =
              ((∑ x : C.carrier, eff_C x * quasiStationaryDist Q_C x) /
                (1 - γ * Matrix.perronRoot Q_C)) * (w_C s / quasiStationaryDist Q_C s)) ∨
        (Subsingleton C.carrier ∧ Q_C = 0 ∧ Matrix.perronRoot Q_C = 0 ∧
          ∀ s : C.carrier, v s.1 = eff_C s))) := by
  intro P r v
  have hP := M.inducedTransition_mem_rowStochastic π
  have hdec := valueFunction_decomposition_pagerank hP hγ0 hγ1 r
  refine ⟨fun C _ hC ↦ ?_, fun C _ hC ↦ ?_⟩
  · obtain ⟨hP_C, hirr_C, hpos_C, _⟩ := hdec.1 C hC
    obtain ⟨s₀, hs₀⟩ := C.carrier_nonempty
    exact ⟨hP_C, hirr_C, hpos_C (fun s ↦ (hr_pos s.1).le) ⟨⟨s₀, hs₀⟩, hr_pos s₀⟩⟩
  · obtain ⟨hQ_strict, hQ_lam, _, hbranch⟩ := hdec.2 C hC
    refine ⟨hQ_strict, hQ_lam, ?_⟩
    rcases hbranch with ⟨hQ_irr, hpos_C, _⟩ | hsing
    · obtain ⟨s₀, hs₀⟩ := C.carrier_nonempty
      have heff_nn : ∀ s : C.carrier, 0 ≤ effectiveReward P γ r v C s := fun s ↦
        (effectiveReward_nonneg_of_nonneg hP hγ0 hγ1 (fun x ↦ (hr_pos x).le) C s).1
      have heff_pos : 0 < effectiveReward P γ r v C ⟨s₀, hs₀⟩ :=
        (effectiveReward_nonneg_of_nonneg hP hγ0 hγ1 (fun x ↦ (hr_pos x).le) C ⟨s₀, hs₀⟩).2
          (hr_pos s₀)
      exact Or.inl ⟨hQ_irr, hpos_C heff_nn ⟨⟨s₀, hs₀⟩, heff_pos⟩⟩
    · exact Or.inr hsing

end GeneralDecompositionTheorem

/-! ### 4. Concrete `Fin 2` Section 3.3 witnesses -/

section ErrataWitnesses

/-- **Downstream-discount witness (`conference_final.tex:693, 710`)**: on `P = !![1/2, 1/2; 0, 1]`
with `r = ![1, 1]` and `γ = 1/2`, state `0` is transient (`¬ (toSCC 0).IsSink`) and state `1` is
recurrent (`(toSCC 1).IsSink`). The true value function is `v = ![2, 2]`, while omitting `γ` in the
downstream coupling yields `r 0 + P 0 1 * v 1 = 2`, giving `(1 - γ * Q)⁻¹ * ![2] = ![8 / 3] ≠ ![2]`.
Including `γ` recovers `effectiveReward P (1/2) r v C₀ ⟨0, _⟩ = 3 / 2` and `v 0 = 2`. -/
theorem finTwoTransient_missing_gamma_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
    let r : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let γ : ℝ := 1 / 2
    let v := valueFunction P γ r
    let C₀ := P.supportDigraph.toSCC 0
    P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ ¬ C₀.IsSink ∧ (P.supportDigraph.toSCC 1).IsSink ∧
      v = ![(2 : ℝ), 2] ∧
      effectiveReward P γ r v C₀ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩ = 3 / 2 ∧
      r 0 + P 0 1 * v 1 = 2 ∧
      ((1 - γ * P 0 0)⁻¹ * (r 0 + P 0 1 * v 1)) ≠ v 0 ∧
      ((1 - γ * P 0 0)⁻¹ *
        effectiveReward P γ r v C₀ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩) = v 0 := by
  intro P r γ v C₀
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
       fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, P]⟩
  have h01 : P.supportDigraph.Adj 0 1 := (P.supportDigraph_adj 0 1).mpr (by norm_num [P])
  have h1_only : ∀ t : Fin 2, P.supportDigraph.Adj 1 t → t = 1 := fun t ht ↦ by
    rw [P.supportDigraph_adj] at ht; fin_cases t <;> [norm_num [P] at ht; rfl]
  have h1_reach : ∀ {x : Fin 2}, ReflTransGen P.supportDigraph.Adj 1 x → x = 1 := by
    intro x hx; induction hx with
    | refl => rfl
    | tail _ hbc ih => subst ih; exact h1_only _ hbc
  have hno10 : ¬ ReflTransGen P.supportDigraph.Adj 1 0 := fun h ↦ absurd (h1_reach h) (by decide)
  have h1notC0 : (1 : Fin 2) ∉ C₀.carrier := fun hmem ↦
    hno10 (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hmem).symm).2
  have hC0_not_sink : ¬ C₀.IsSink := fun hsink ↦
    h1notC0 (hsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self _ 0) h01)
  have hC1_sink : (P.supportDigraph.toSCC 1).IsSink := by
    rw [Digraph.SCC.isSink_iff_forall_adj]
    intro u hu t hut
    have hu1 : u = 1 := h1_reach (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)).2
    subst hu1; rw [h1_only t hut]; exact Digraph.SCC.mem_carrier_self _ 1
  have hv : v = ![(2 : ℝ), 2] := by
    have hbell : IsBellmanSolution P γ r ![(2 : ℝ), 2] := by
      rw [isBellmanSolution_iff]; ext i
      fin_cases i <;> norm_num [P, r, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((isBellmanSolution_iff_eq_valueFunction hP (by norm_num) (by norm_num) r
      ![(2 : ℝ), 2]).mp hbell).symm
  have hC0_fin : C₀.finset = {0} := by
    ext x; simp only [Digraph.SCC.mem_finset, Finset.mem_singleton]
    fin_cases x
    · simp [C₀]
    · constructor
      · intro heq; exfalso; exact h1notC0 (Digraph.SCC.mem_carrier.mpr heq)
      · intro h; cases h
  have heff : effectiveReward P γ r v C₀ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩ = 3 / 2 := by
    rw [effectiveReward_apply, hC0_fin, hv]
    have hdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
    rw [hdiff, Finset.sum_singleton]; norm_num [P, r, γ]
  refine ⟨hP, hC0_not_sink, hC1_sink, hv, heff, ?_, ?_, ?_⟩
  · rw [hv]; norm_num [P, r]
  · rw [hv]; norm_num [P, r, γ]
  · rw [heff, hv]; norm_num [P, γ]

/-- **Zero-self-loop transient singleton witness (`conference_final.tex:637, 666–696`)**: on
`P = !![0, 1; 0, 1]` with `r = ![1, 2]` and `γ = 1/2`, state `0` forms a singleton transient SCC
whose principal submatrix `Q₀ = submatrixClass P C₀.carrier` vanishes identically
(`¬ Q₀.IsIrreducible`, `Matrix.perronRoot Q₀ = 0`). The value function is `v = ![3, 4]`, directly
matching `v 0 = effectiveReward P (1/2) r v C₀ ⟨0, _⟩ = 1 + (1/2) * 4 = 3`. -/
theorem finTwoZeroSelfLoop_singleton_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 1]]
    let r : Fin 2 → ℝ := ![(1 : ℝ), 2]
    let γ : ℝ := 1 / 2
    let v := valueFunction P γ r
    let C₀ := P.supportDigraph.toSCC 0
    let Q₀ := Matrix.submatrixClass P C₀.carrier
    P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ ¬ C₀.IsSink ∧ Subsingleton C₀.carrier ∧
      Q₀ = 0 ∧ ¬ Q₀.IsIrreducible ∧
      (∀ [Fintype C₀.carrier], Matrix.perronRoot Q₀ = 0) ∧
      v = ![(3 : ℝ), 4] ∧
      v 0 = effectiveReward P γ r v C₀ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩ := by
  intro P r γ v C₀ Q₀
  have hP : P ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
       fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, P]⟩
  have h01 : P.supportDigraph.Adj 0 1 := (P.supportDigraph_adj 0 1).mpr (by norm_num [P])
  have h1_only : ∀ t : Fin 2, P.supportDigraph.Adj 1 t → t = 1 := fun t ht ↦ by
    rw [P.supportDigraph_adj] at ht; fin_cases t <;> [norm_num [P] at ht; rfl]
  have h1_reach : ∀ {x : Fin 2}, ReflTransGen P.supportDigraph.Adj 1 x → x = 1 := by
    intro x hx; induction hx with
    | refl => rfl
    | tail _ hbc ih => subst ih; exact h1_only _ hbc
  have hno10 : ¬ ReflTransGen P.supportDigraph.Adj 1 0 := fun h ↦ absurd (h1_reach h) (by decide)
  have h1notC0 : (1 : Fin 2) ∉ C₀.carrier := fun hmem ↦
    hno10 (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hmem).symm).2
  have hC0_not_sink : ¬ C₀.IsSink := fun hsink ↦
    h1notC0 (hsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self _ 0) h01)
  have hsub : Subsingleton C₀.carrier := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hb h1notC0
    · exact absurd ha h1notC0
    · exact absurd ha h1notC0⟩
  have hQ0 : Q₀ = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = 0 := by
      fin_cases a
      · rfl
      · exact absurd ha h1notC0
    have hb0 : b = 0 := by
      fin_cases b
      · rfl
      · exact absurd hb h1notC0
    simp [Q₀, Matrix.submatrixClass_apply, P, ha0, hb0]
  have hnot_irr : ¬ Q₀.IsIrreducible := by
    intro hirr
    have _ : Fintype C₀.carrier := Fintype.ofFinite _
    obtain ⟨k, _, hk⟩ := hirr.hasAccess
      ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩
    rw [hQ0, zero_pow (Nat.ne_of_gt ‹0 < k›), Matrix.zero_apply] at hk
    exact (lt_irrefl 0) hk
  have hρ0 : ∀ [Fintype C₀.carrier], Matrix.perronRoot Q₀ = 0 := fun [Fintype C₀.carrier] ↦ by
    have _ : Nonempty C₀.carrier := C₀.carrier_nonempty.to_subtype
    rw [hQ0]
    refine le_antisymm ?_ (Matrix.perronRoot_nonneg 0)
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (ι := C₀.carrier)
      (A := 0) (fun _ _ ↦ le_rfl) Nat.one_pos (M := θ) fun _ ↦ by
      simp [pow_one, hθ]
    exact (by simpa using hlt.le)
  have hv : v = ![(3 : ℝ), 4] := by
    have hbell : IsBellmanSolution P γ r ![(3 : ℝ), 4] := by
      rw [isBellmanSolution_iff]; ext i
      fin_cases i <;> norm_num [P, r, γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((isBellmanSolution_iff_eq_valueFunction hP (by norm_num) (by norm_num) r
      ![(3 : ℝ), 4]).mp hbell).symm
  have hC0_fin : C₀.finset = {0} := by
    ext x; simp only [Digraph.SCC.mem_finset, Finset.mem_singleton]
    fin_cases x
    · simp [C₀]
    · constructor
      · intro heq; exfalso; exact h1notC0 (Digraph.SCC.mem_carrier.mpr heq)
      · intro h; cases h
  have heff : effectiveReward P γ r v C₀ ⟨0, Digraph.SCC.mem_carrier_self _ 0⟩ = 3 := by
    rw [effectiveReward_apply, hC0_fin, hv]
    have hdiff : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
    rw [hdiff, Finset.sum_singleton]; norm_num [P, r, γ]
  refine ⟨hP, hC0_not_sink, hsub, hQ0, hnot_irr, hρ0, hv, ?_⟩
  rw [heff, hv]; rfl

end ErrataWitnesses

end Papers.arxiv_2605_00532
