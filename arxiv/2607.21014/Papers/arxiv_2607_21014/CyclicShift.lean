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

public import Papers.arxiv_2607_21014.CompleteGraph

/-!
# Cyclic-Shift Protocol (Protocol 2), Symmetry, and Rate Invariance for $K_N$

This module formalizes Protocol 2 (`subsec:cyclic_shift`) of `arXiv:2607.21014v1` on the complete
graph $K_N = (\mathcal{V}, \mathcal{E})$, proving deterministic and information-theoretic
correctness, the exact mixture query law (`eq:mix_dist`), server-symmetry of all marginal query
and response laws (hence identical `shiftMILeakage` and `shiftMaxLeakage` across all servers),
and expected-download / rate invariance under Theorem 4 (`thm:shift_leakage`). Theorem 4's leakage
bounds and Remark 6's strict-improvement and mixture-tightness results are proved in
`Papers.arxiv_2607_21014.CyclicShiftGain`. All results in this module rely solely on standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.shiftIndexEquiv`,
  `Papers.arxiv_2607_21014.shiftPartition`: cyclic relabeling of a sequential partition on
  `completeGraph V` by offset `r : Fin (Fintype.card V)`.
* `Papers.arxiv_2607_21014.ShiftOutcome`,
  `Papers.arxiv_2607_21014.shiftMeasure`,
  `Papers.arxiv_2607_21014.shiftQuery`,
  `Papers.arxiv_2607_21014.shiftResponse`,
  `Papers.arxiv_2607_21014.shiftDesiredEdge`,
  `Papers.arxiv_2607_21014.shiftDesiredFileBit`: Protocol 2 sample space, independent uniform
  shift offset, queries, responses, and target file bit.
* `Papers.arxiv_2607_21014.sum_shiftResponse_eq_desiredFileBit`,
  `Papers.arxiv_2607_21014.condEntropyBits_desiredFileBit_shift_eq_zero`: deterministic recovery
  and vanishing conditional entropy for Protocol 2.
* `Papers.arxiv_2607_21014.prob_desiredEdge_shiftQuery_eq`,
  `Papers.arxiv_2607_21014.shiftQuery_eq_map_symmetry`: exact mixture query law (`eq:mix_dist`)
  and server-to-server cyclic symmetry of `(θ, Q_n, A_n)`.
* `Papers.arxiv_2607_21014.shiftMILeakage`,
  `Papers.arxiv_2607_21014.shiftMaxLeakage`,
  `Papers.arxiv_2607_21014.shiftExpectedDownload`,
  `Papers.arxiv_2607_21014.shiftRate`: Protocol 2 leakage metrics, identical across all servers,
  and exact download and rate invariance `shiftExpectedDownload_eq` and `shiftRate_eq`.

## Source correspondence

* Section V-B (`subsec:cyclic_shift`, Protocol 2, equation `eq:mix_dist`) and Theorem 4
  (`thm:shift_leakage`, identical marginal distribution, identical leakages, and rate invariance
  parts) of `main.tex`.

## Formalization Notes

None (Remark 6 and Theorem 4 leakage bounds are treated in `CyclicShiftGain.lean`).
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory SimpleGraph PaperLib

section ShiftPartitionDefs

private lemma mod_sub_mod_add {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + (N - b)) % N + b) % N = a := by
  rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hb.le, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma add_mod_sub_mod {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b) % N + (N - b)) % N = a := by
  rw [Nat.mod_add_mod, add_assoc, add_comm b (N - b), Nat.sub_add_cancel hb.le,
    Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Cyclic index permutation $s \mapsto (s + r) \bmod N$ on `Fin (Fintype.card V)`. -/
def shiftIndexEquiv (V : Type*) [Fintype V] (r : Fin (Fintype.card V)) :
    Fin (Fintype.card V) ≃ Fin (Fintype.card V) where
  toFun s := ⟨(s.val + r.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos r)⟩
  invFun t := ⟨(t.val + (Fintype.card V - r.val)) % Fintype.card V, Nat.mod_lt _ (Fin.pos r)⟩
  left_inv s := Fin.ext (add_mod_sub_mod s.isLt r.isLt)
  right_inv t := Fin.ext (mod_sub_mod_add t.isLt r.isLt)

@[simp]
theorem shiftIndexEquiv_apply_val {V : Type*} [Fintype V] (r s : Fin (Fintype.card V)) :
    (shiftIndexEquiv V r s).val = (s.val + r.val) % Fintype.card V := by
  rfl

@[simp]
theorem shiftIndexEquiv_symm_apply_val {V : Type*} [Fintype V] (r t : Fin (Fintype.card V)) :
    ((shiftIndexEquiv V r).symm t).val = (t.val + (Fintype.card V - r.val)) % Fintype.card V := by
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cyclic vertex permutation on `V` induced by a partition `P` of `completeGraph V` and shift
offset `r`: maps the vertex at original position `s` to the vertex at position `(s + r) mod N`. -/
noncomputable def shiftVertexPerm (P : SeqIndepPartition (completeGraph V))
    (r : Fin (Fintype.card V)) : V ≃ V :=
  P.completePartEquiv.symm.trans ((shiftIndexEquiv V r).trans P.completePartEquiv)

@[simp]
theorem shiftVertexPerm_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (r s : Fin (Fintype.card V)) :
    shiftVertexPerm P r (P.completePartEquiv s) = P.completePartEquiv (shiftIndexEquiv V r s) := by
  simp [shiftVertexPerm]

/-- Relabeled sequential independent-set partition of `completeGraph V` under cyclic shift `r`:
part `s` consists of the unique vertex originally at position `(s + r) mod N`. -/
noncomputable def shiftPartition (P : SeqIndepPartition (completeGraph V))
    (r : Fin (Fintype.card V)) : SeqIndepPartition (completeGraph V) where
  numParts := Fintype.card V
  parts s := {P.completePartEquiv (shiftIndexEquiv V r s)}
  parts_nonempty s := ⟨P.completePartEquiv (shiftIndexEquiv V r s), Finset.mem_singleton_self _⟩
  pairwise_disjoint s t hst := by
    dsimp only
    rw [Finset.disjoint_singleton]
    exact fun h ↦ hst ((shiftIndexEquiv V r).injective (P.completePartEquiv.injective h))
  biUnion_eq_univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_singleton, true_and, iff_true]
    refine ⟨(shiftIndexEquiv V r).symm (P.completePartEquiv.symm v), ?_⟩
    simp
  isIndepSet_parts s := by
    intro u hu v hv hne
    change u ∈ ({P.completePartEquiv (shiftIndexEquiv V r s)} : Finset V) at hu
    change v ∈ ({P.completePartEquiv (shiftIndexEquiv V r s)} : Finset V) at hv
    rw [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) hne
  exists_adj_of_lt s t hst v hv := by
    rw [Finset.mem_singleton] at hv
    refine ⟨P.completePartEquiv (shiftIndexEquiv V r s), Finset.mem_singleton_self _, ?_⟩
    rw [hv]
    intro h
    exact hst.ne ((shiftIndexEquiv V r).injective (P.completePartEquiv.injective h))

private lemma mod_add_sub_mod_add_sub {N a b : ℕ} (hb : b < N) :
    (a + (N - (a + (N - b)) % N)) % N = b := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le b) hb
  set k := (a + (N - b)) % N
  set q := (a + (N - b)) / N
  have hdiv : N * q + k = a + (N - b) := Nat.div_add_mod (a + (N - b)) N
  have hk : k < N := Nat.mod_lt _ hN
  have heq : a + (N - k) = b + N * q := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

@[simp]
theorem shiftPartition_numParts (P : SeqIndepPartition (completeGraph V))
    (r : Fin (Fintype.card V)) :
    (shiftPartition P r).numParts = Fintype.card V := by
  rfl

@[simp]
theorem shiftPartition_parts (P : SeqIndepPartition (completeGraph V))
    (r s : Fin (Fintype.card V)) :
    (shiftPartition P r).parts ⟨s.val, by rw [shiftPartition_numParts]; exact s.isLt⟩ =
      {P.completePartEquiv (shiftIndexEquiv V r s)} := by
  rfl

@[simp]
theorem shiftPartition_partIdx_completePartEquiv_val (P : SeqIndepPartition (completeGraph V))
    (r s : Fin (Fintype.card V)) :
    ((shiftPartition P r).partIdx (P.completePartEquiv s)).val =
      ((shiftIndexEquiv V r).symm s).val := by
  have hmem : P.completePartEquiv s ∈
      (shiftPartition P r).parts ⟨((shiftIndexEquiv V r).symm s).val, by
        rw [shiftPartition_numParts]; exact ((shiftIndexEquiv V r).symm s).isLt⟩ := by
    rw [shiftPartition_parts, Finset.mem_singleton]
    simp
  exact congrArg Fin.val ((shiftPartition P r).partIdx_eq_of_mem hmem)

theorem shiftPartition_partIdx_val (P : SeqIndepPartition (completeGraph V))
    (r : Fin (Fintype.card V)) (v : V) :
    ((shiftPartition P r).partIdx v).val =
      ((P.completePartEquiv.symm v).val + (Fintype.card V - r.val)) % Fintype.card V := by
  have hv : v = P.completePartEquiv (P.completePartEquiv.symm v) :=
    (Equiv.apply_symm_apply _ _).symm
  conv_lhs => rw [hv, shiftPartition_partIdx_completePartEquiv_val]
  rfl

/-- Shift index `r` placing server `n` at position `s` in `shiftPartition P r`. -/
noncomputable def rOfPos (P : SeqIndepPartition (completeGraph V)) (n : V)
    (s : Fin (Fintype.card V)) : Fin (Fintype.card V) :=
  ⟨((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V,
    Nat.mod_lt _ (Fin.pos s)⟩

/-- For any fixed server `n : V`, `rOfPos P n` gives the bijection between target positions `s`
and shift offsets `r` placing `n` at position `s`. -/
noncomputable def shiftPosEquiv (P : SeqIndepPartition (completeGraph V)) (n : V) :
    Fin (Fintype.card V) ≃ Fin (Fintype.card V) where
  toFun s := rOfPos P n s
  invFun r :=
    Fin.cast (shiftPartition_numParts P r) ((shiftPartition P r).partIdx n)
  left_inv s := by
    dsimp only
    rw [Fin.ext_iff, Fin.val_cast, shiftPartition_partIdx_val]
    exact mod_add_sub_mod_add_sub s.isLt
  right_inv r := by
    dsimp only
    rw [Fin.ext_iff]
    dsimp only [rOfPos]
    rw [Fin.val_cast, shiftPartition_partIdx_val]
    exact mod_add_sub_mod_add_sub r.isLt

@[simp]
theorem shiftPosEquiv_apply (P : SeqIndepPartition (completeGraph V)) (n : V)
    (s : Fin (Fintype.card V)) :
    shiftPosEquiv P n s = rOfPos P n s := by
  rfl

@[simp]
theorem shiftPartition_partIdx_rOfPos (P : SeqIndepPartition (completeGraph V)) (n : V)
    (s : Fin (Fintype.card V)) :
    ((shiftPartition P (rOfPos P n s)).partIdx n).val = s.val := by
  have h := congrArg Fin.val ((shiftPosEquiv P n).left_inv s)
  simpa [shiftPosEquiv] using h

end ShiftPartitionDefs

section ShiftProtocolModel

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- Sample space of Protocol 2 (cyclic-shift biased protocol) on `completeGraph V`: a Protocol 1
outcome together with the private uniform cyclic shift offset $R \in [N]$. -/
abbrev ShiftOutcome : Type _ :=
  ProtocolOutcome (completeGraph V) × Fin (Fintype.card V)

/-- Joint probability measure of Protocol 2 on `ShiftOutcome V`: independent product of
`protocolMeasure (completeGraph V) p` and the uniform distribution on `Fin (Fintype.card V)`
(when `2 ≤ Fintype.card V` and `p ∈ [0, 1]`, and the zero measure otherwise). -/
noncomputable def shiftMeasure (p : ℝ) : Measure (ShiftOutcome V) := by
  classical
  exact if h : 2 ≤ Fintype.card V ∧ p ∈ Set.Icc 0 1 then
    let _ : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    (protocolMeasure (completeGraph V) p).prod
      (PMF.uniformFintype (Fin (Fintype.card V))).toMeasure
  else 0

variable {V}

theorem shiftMeasure_eq_prod (hN : 2 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    let _ : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
    shiftMeasure V p =
      (protocolMeasure (completeGraph V) p).prod
        (PMF.uniformFintype (Fin (Fintype.card V))).toMeasure := by
  classical
  simp [shiftMeasure, hN, hp]

theorem isProbabilityMeasure_shiftMeasure (hN : 2 ≤ Fintype.card V) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (shiftMeasure V p) := by
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  rw [shiftMeasure_eq_prod hN hp]
  infer_instance

theorem shiftMeasure_real_singleton (hN : 2 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (ω : ProtocolOutcome (completeGraph V)) (r : Fin (Fintype.card V)) :
    (shiftMeasure V p).real {(ω, r)} =
      (protocolMeasure (completeGraph V) p).real {ω} * (Fintype.card V : ℝ)⁻¹ := by
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  rw [shiftMeasure_eq_prod hN hp, ← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  congr 1
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r),
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]

/-- Desired file edge $\theta$ extracted from a `ShiftOutcome`. -/
def shiftDesiredEdge (x : ShiftOutcome V) : ↥(completeGraph V).edgeFinset :=
  x.1.desiredEdge

/-- Desired file bit $W_\theta$ extracted from a `ShiftOutcome`. -/
def shiftDesiredFileBit (x : ShiftOutcome V) : ZMod 2 :=
  desiredFileBit x.1

/-- Private shift offset $R$ extracted from a `ShiftOutcome`. -/
def shiftOffset (x : ShiftOutcome V) : Fin (Fintype.card V) :=
  x.2

/-- Query vector sent to server `n` under Protocol 2 (`shiftPartition P x.2`). -/
noncomputable def shiftQuery (P : SeqIndepPartition (completeGraph V)) (n : V)
    (x : ShiftOutcome V) : ↥((completeGraph V).neighborFinset n) → ZMod 2 :=
  query (shiftPartition P x.2) n x.1

/-- Linear response $A_n$ returned by server `n` under Protocol 2. -/
noncomputable def shiftResponse (P : SeqIndepPartition (completeGraph V)) (n : V)
    (x : ShiftOutcome V) : ZMod 2 :=
  response (shiftPartition P x.2) n x.1

theorem shiftDesiredEdge_def (x : ShiftOutcome V) :
    shiftDesiredEdge x = x.1.desiredEdge := by
  rfl

theorem shiftDesiredFileBit_def (x : ShiftOutcome V) :
    shiftDesiredFileBit x = desiredFileBit x.1 := by
  rfl

theorem shiftOffset_def (x : ShiftOutcome V) :
    shiftOffset x = x.2 := by
  rfl

theorem shiftQuery_def (P : SeqIndepPartition (completeGraph V)) (n : V) (x : ShiftOutcome V) :
    shiftQuery P n x = query (shiftPartition P x.2) n x.1 := by
  rfl

theorem shiftResponse_def (P : SeqIndepPartition (completeGraph V)) (n : V) (x : ShiftOutcome V) :
    shiftResponse P n x = response (shiftPartition P x.2) n x.1 := by
  rfl

/-- Deterministic correctness of Protocol 2: for every outcome and shift offset, the XOR sum of all
server responses recovers the desired file bit $W_\theta$. -/
theorem sum_shiftResponse_eq_desiredFileBit (P : SeqIndepPartition (completeGraph V))
    (x : ShiftOutcome V) :
    (∑ n : V, shiftResponse P n x) = shiftDesiredFileBit x :=
  sum_response_eq_desiredFileBit (shiftPartition P x.2) x.1

/-- Information-theoretic correctness of Protocol 2: $H(W_\theta \mid Q_{[\mathcal{V}]},
A_{[\mathcal{V}]}) = 0$. -/
theorem condEntropyBits_desiredFileBit_shift_eq_zero (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    InformationTheory.condEntropyRVReal (shiftDesiredFileBit (V := V))
      (fun x ↦ (fun n ↦ shiftQuery P n x, fun n ↦ shiftResponse P n x))
      (shiftMeasure V p) / Real.log 2 = 0 := by
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  let obs : ShiftOutcome V →
      (∀ n : V, ↥((completeGraph V).neighborFinset n) → ZMod 2) × (V → ZMod 2) :=
    fun x ↦ (fun n ↦ shiftQuery P n x, fun n ↦ shiftResponse P n x)
  let dec : (∀ n : V, ↥((completeGraph V).neighborFinset n) → ZMod 2) × (V → ZMod 2) → ZMod 2 :=
    fun z ↦ ∑ n : V, z.2 n
  have hrec : (shiftDesiredFileBit (V := V) : ShiftOutcome V → ZMod 2) = dec ∘ obs := by
    funext x
    exact (sum_shiftResponse_eq_desiredFileBit P x).symm
  rw [hrec, InformationTheory.condEntropyRVReal_comp_self Measurable.of_discrete
    Measurable.of_discrete.aemeasurable, zero_div]

/-- Per-server mutual information leakage of Protocol 2 at server `n`, measured in bits. -/
noncomputable def shiftMILeakage (P : SeqIndepPartition (completeGraph V)) (p : ℝ) (n : V) : ℝ :=
  (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
    ((↥((completeGraph V).neighborFinset n) → ZMod 2) × ZMod 2) (ShiftOutcome V)
    ⊤ inferInstance inferInstance shiftDesiredEdge
    (fun x ↦ (shiftQuery P n x, shiftResponse P n x)) (shiftMeasure V p)).toReal / Real.log 2

theorem shiftMILeakage_def (P : SeqIndepPartition (completeGraph V)) (p : ℝ) (n : V) :
    shiftMILeakage P p n =
      (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
        ((↥((completeGraph V).neighborFinset n) → ZMod 2) × ZMod 2) (ShiftOutcome V)
        ⊤ inferInstance inferInstance shiftDesiredEdge
        (fun x ↦ (shiftQuery P n x, shiftResponse P n x)) (shiftMeasure V p)).toReal /
        Real.log 2 := by
  rfl

/-- Per-server maximal leakage of Protocol 2 at server `n`, measured in bits. -/
noncomputable def shiftMaxLeakage (P : SeqIndepPartition (completeGraph V)) (p : ℝ) (n : V) : ℝ :=
  InformationTheory.maximalLeakageRV shiftDesiredEdge (shiftQuery P n) (shiftMeasure V p) /
    Real.log 2

theorem shiftMaxLeakage_def (P : SeqIndepPartition (completeGraph V)) (p : ℝ) (n : V) :
    shiftMaxLeakage P p n =
      InformationTheory.maximalLeakageRV shiftDesiredEdge (shiftQuery P n) (shiftMeasure V p) /
        Real.log 2 := by
  rfl

/-- Expected total download of Protocol 2 across all servers, measured in bits. -/
noncomputable def shiftExpectedDownload (P : SeqIndepPartition (completeGraph V)) (p : ℝ) : ℝ :=
  ∑ n : V,
    InformationTheory.condEntropyRVReal (shiftResponse P n) (shiftQuery P n)
      (shiftMeasure V p) / Real.log 2

theorem shiftExpectedDownload_def (P : SeqIndepPartition (completeGraph V)) (p : ℝ) :
    shiftExpectedDownload P p =
      ∑ n : V,
        InformationTheory.condEntropyRVReal (shiftResponse P n) (shiftQuery P n)
          (shiftMeasure V p) / Real.log 2 := by
  rfl

/-- Achievable rate $R_{\mathrm{shift}} = 1 / \mathbb{E}[D_{\mathrm{shift}}]$ of Protocol 2. -/
noncomputable def shiftRate (P : SeqIndepPartition (completeGraph V)) (p : ℝ) : ℝ :=
  1 / shiftExpectedDownload P p

theorem shiftRate_def (P : SeqIndepPartition (completeGraph V)) (p : ℝ) :
    shiftRate P p = 1 / shiftExpectedDownload P p := by
  rfl

end ShiftProtocolModel

section MixtureAndSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private lemma map_pair_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure (ShiftOutcome V)) (f : ShiftOutcome V → α) (g : ShiftOutcome V → β)
    (a : α) (b : β) :
    (μ.map fun x ↦ (f x, g x)).real {(a, b)} = μ.real {x | g x = b ∧ f x = a} := by
  have hmeas : AEMeasurable (fun x ↦ (f x, g x)) μ := Measurable.of_discrete.aemeasurable
  rw [Measure.real, Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton (a, b)),
    Measure.real]
  congr 2; ext x; simp [and_comm]

private lemma map_snd_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure (ShiftOutcome V)) (f : ShiftOutcome V → α) (g : ShiftOutcome V → β) (b : β) :
    (μ.map fun x ↦ (f x, g x)).snd.real {b} = μ.real {x | g x = b} := by
  have hf : AEMeasurable f μ := Measurable.of_discrete.aemeasurable
  have hg : AEMeasurable g μ := Measurable.of_discrete.aemeasurable
  rw [Measure.snd_map_prodMk₀ hf hg, Measure.real,
    Measure.map_apply_of_aemeasurable hg (measurableSet_singleton b), Measure.real]
  rfl

private lemma shiftMeasure_real_eq_sum_avg (hN : 2 ≤ Fintype.card V) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (S : Set (ShiftOutcome V)) :
    (shiftMeasure V p).real S =
      (Fintype.card V : ℝ)⁻¹ * ∑ r : Fin (Fintype.card V),
        (protocolMeasure (completeGraph V) p).real {ω | (ω, r) ∈ S} := by
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  have hE := edgeFinset_nonempty_completeGraph hN
  have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
    isProbabilityMeasure_protocolMeasure hE hp
  classical
  have hsumS : (shiftMeasure V p).real S =
      ∑ x : ShiftOutcome V, if x ∈ S then (shiftMeasure V p).real {x} else 0 := by
    conv_lhs =>
      rw [show S = ((Finset.univ.filter (· ∈ S) : Finset (ShiftOutcome V)) : Set (ShiftOutcome V))
        by ext x; simp]
    rw [Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (shiftMeasure V p) _, Finset.sum_filter]
    rfl
  rw [hsumS, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr :
      (∑ ω : ProtocolOutcome (completeGraph V),
        if (ω, r) ∈ S then (shiftMeasure V p).real {(ω, r)} else 0) =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ ω : ProtocolOutcome (completeGraph V),
          if ω ∈ {ω | (ω, r) ∈ S} then (protocolMeasure (completeGraph V) p).real {ω} else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [shiftMeasure_real_singleton hN hp]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [hcongr, protocolMeasure_real_eq_sum hE hp]

/-- Uniform marginal of the desired file edge $\theta$ under Protocol 2. -/
theorem shiftDesiredEdge_prob (hN : 2 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (e : ↥(completeGraph V).edgeFinset) :
    (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) =
      ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
  have hE := edgeFinset_nonempty_completeGraph hN
  have hpre : ∀ r : Fin (Fintype.card V),
      {ω : ProtocolOutcome (completeGraph V) | (ω, r) ∈ shiftDesiredEdge ⁻¹' {e}} =
        ProtocolOutcome.desiredEdge ⁻¹' {e} := fun _ ↦ rfl
  rw [shiftMeasure_real_eq_sum_avg hN hp]
  simp_rw [hpre, desiredEdge_prob hE hp e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Exact event probability under Protocol 2 of $(\theta = e, Q_n = q)$ (`eq:mix_dist`), expressed
as the uniform average over shift positions $s \in [N]$. -/
theorem prob_desiredEdge_shiftQuery_eq (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (e : ↥(completeGraph V).edgeFinset) (q : ↥((completeGraph V).neighborFinset n) → ZMod 2) :
    (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n x = q} =
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} := by
  rw [shiftMeasure_real_eq_sum_avg hN hp, ← (shiftPosEquiv P n).sum_comp]
  rfl

/-- Conditional probability $P(Q_n = q \mid \theta = e)$ under Protocol 2 equals the uniform
mixture $\frac{1}{N} \sum_{s=1}^N P_s(Q = q \mid \theta = e)$ (`eq:mix_dist`). -/
theorem condProb_shiftQuery_eq_avg (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (e : ↥(completeGraph V).edgeFinset) (q : ↥((completeGraph V).neighborFinset n) → ZMod 2) :
    (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q}) /
        (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e}) =
      (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
        (protocolMeasure (completeGraph V) p).real
          {ω | ω.desiredEdge = e ∧ query (shiftPartition P (rOfPos P n s)) n ω = q} /
          ((completeGraph V).edgeFinset.card : ℝ)⁻¹ := by
  have hinter : shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n ⁻¹' {q} =
      {x : ShiftOutcome V | shiftDesiredEdge x = e ∧ shiftQuery P n x = q} := rfl
  rw [hinter, prob_desiredEdge_shiftQuery_eq hN P hp n e q, shiftDesiredEdge_prob hN hp e,
    ← Finset.sum_div, mul_div_assoc']

/-- Exact conditional response factorization under Protocol 2: $A_n = 0$ deterministically when
$Q_n = 0$ and $A_n \sim \mathrm{Unif}(\mathbb{F}_2)$ independently of $\theta$ given
$Q_n \neq 0$. -/
theorem prob_desiredEdge_shiftQuery_shiftResponse (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (e : ↥(completeGraph V).edgeFinset) (q : ↥((completeGraph V).neighborFinset n) → ZMod 2)
    (a : ZMod 2) :
    (shiftMeasure V p).real
      {x | shiftDesiredEdge x = e ∧ shiftQuery P n x = q ∧ shiftResponse P n x = a} =
      (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n x = q} *
        (if q = 0 then (if a = 0 then 1 else 0) else 1 / 2) := by
  have hE := edgeFinset_nonempty_completeGraph hN
  rw [shiftMeasure_real_eq_sum_avg hN hp, shiftMeasure_real_eq_sum_avg hN hp,
    mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r : Fin (Fintype.card V) ↦ fun _ ↦ ?_
  exact prob_desiredEdge_query_response (shiftPartition P r) hE hp n e q a

/-- Marginal response factorization under Protocol 2:
$P(Q_n = q, A_n = a) = P(Q_n = q) \cdot \gamma(q, a)$. -/
theorem prob_shiftQuery_shiftResponse (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V)
    (q : ↥((completeGraph V).neighborFinset n) → ZMod 2) (a : ZMod 2) :
    (shiftMeasure V p).real {x | shiftQuery P n x = q ∧ shiftResponse P n x = a} =
      (shiftMeasure V p).real {x | shiftQuery P n x = q} *
        (if q = 0 then (if a = 0 then 1 else 0) else 1 / 2) := by
  have hE := edgeFinset_nonempty_completeGraph hN
  rw [shiftMeasure_real_eq_sum_avg hN hp, shiftMeasure_real_eq_sum_avg hN hp,
    mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r : Fin (Fintype.card V) ↦ fun _ ↦ ?_
  exact prob_query_response (shiftPartition P r) hE hp n q a

/-- Reduction of Protocol 2 MI leakage from `(Q_n, A_n)` to `Q_n`. -/
theorem shiftMILeakage_eq_mutualInfo_query (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    shiftMILeakage P p n =
      (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
        (↥((completeGraph V).neighborFinset n) → ZMod 2) (ShiftOutcome V)
        ⊤ inferInstance inferInstance shiftDesiredEdge
        (shiftQuery P n) (shiftMeasure V p)).toReal / Real.log 2 := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  let θ : ShiftOutcome V → ↥(completeGraph V).edgeFinset := shiftDesiredEdge
  let Q : ShiftOutcome V → (↥((completeGraph V).neighborFinset n) → ZMod 2) := shiftQuery P n
  let A : ShiftOutcome V → ZMod 2 := shiftResponse P n
  let μ : Measure (ShiftOutcome V) := shiftMeasure V p
  have hθ : AEMeasurable θ μ := Measurable.of_discrete.aemeasurable
  have hQ : AEMeasurable Q μ := Measurable.of_discrete.aemeasurable
  have hA : AEMeasurable A μ := Measurable.of_discrete.aemeasurable
  have hcmi : InformationTheory.condMutualInfoRVReal θ A Q μ = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff hθ hA hQ]
    intro e a q
    have hs₁ : θ ⁻¹' {e} ∩ (A ⁻¹' {a} ∩ Q ⁻¹' {q}) =
        {x | shiftDesiredEdge x = e ∧ shiftQuery P n x = q ∧ shiftResponse P n x = a} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, θ, A, Q]; tauto
    have hs₃ : θ ⁻¹' {e} ∩ Q ⁻¹' {q} = {x | shiftDesiredEdge x = e ∧ shiftQuery P n x = q} := rfl
    have hs₄ : A ⁻¹' {a} ∩ Q ⁻¹' {q} = {x | shiftQuery P n x = q ∧ shiftResponse P n x = a} := by
      ext x; simp [A, Q, and_comm]
    have hs₂ : Q ⁻¹' {q} = {x | shiftQuery P n x = q} := rfl
    rw [hs₁, hs₃, hs₄, hs₂, prob_desiredEdge_shiftQuery_shiftResponse hN P hp n e q a,
      prob_shiftQuery_shiftResponse hN P hp n q a]
    ring
  have hcmi_sym : InformationTheory.condMutualInfoRVReal A θ Q μ = 0 := by
    rw [InformationTheory.condMutualInfoRVReal_comm hA hθ hQ, hcmi]
  have hcond_eq : InformationTheory.condEntropyRVReal A (fun x ↦ (θ x, Q x)) μ =
      InformationTheory.condEntropyRVReal A Q μ := by
    linarith [InformationTheory.condMutualInfoRVReal_eq_cond_sub hA hθ hQ]
  have hcond_swap : InformationTheory.condEntropyRVReal A (fun x ↦ (Q x, θ x)) μ =
      InformationTheory.condEntropyRVReal A Q μ := by
    have heqv : InformationTheory.condEntropyRVReal A (fun x ↦ (Q x, θ x)) μ =
        InformationTheory.condEntropyRVReal A (fun x ↦ (θ x, Q x)) μ := by
      change InformationTheory.condEntropyRVReal A
        (MeasurableEquiv.prodComm ∘ fun x ↦ (θ x, Q x)) μ = _
      exact InformationTheory.condEntropyRVReal_comp_equiv_right
        MeasurableEquiv.prodComm hA (hθ.prodMk hQ)
    exact heqv.trans hcond_eq
  have hjoint_ent : InformationTheory.shannonEntropyRVReal (fun x ↦ (Q x, A x)) μ =
      InformationTheory.shannonEntropyRVReal Q μ + InformationTheory.condEntropyRVReal A Q μ :=
    InformationTheory.shannonEntropyRVReal_prod_eq_left hQ hA
  have hcond_joint : InformationTheory.condEntropyRVReal (fun x ↦ (Q x, A x)) θ μ =
      InformationTheory.condEntropyRVReal Q θ μ + InformationTheory.condEntropyRVReal A Q μ := by
    have heqv : InformationTheory.condEntropyRVReal (fun x ↦ (Q x, A x)) θ μ =
        InformationTheory.condEntropyRVReal (fun x ↦ (A x, Q x)) θ μ := by
      change InformationTheory.condEntropyRVReal
        (MeasurableEquiv.prodComm ∘ fun x ↦ (A x, Q x)) θ μ = _
      exact InformationTheory.condEntropyRVReal_comp_equiv_left
        MeasurableEquiv.prodComm (hA.prodMk hQ) hθ
    rw [heqv, InformationTheory.condEntropyRVReal_prod_left hA hQ hθ, hcond_swap]
  have hmi_eq : (InformationTheory.mutualInfoRV θ (fun x ↦ (Q x, A x)) μ).toReal =
      (InformationTheory.mutualInfoRV θ Q μ).toReal := by
    rw [InformationTheory.mutualInfoRV_comm hθ (hQ.prodMk hA),
      InformationTheory.mutualInfoRV_comm hθ hQ,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hQ.prodMk hA) hθ,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQ hθ,
      hjoint_ent, hcond_joint]
    ring
  rw [shiftMILeakage_def]
  exact congrArg (· / Real.log 2) hmi_eq

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma mem_edgeFinset_completeGraph_iff {u v : V} :
    s(u, v) ∈ (completeGraph V).edgeFinset ↔ u ≠ v := by
  simp

/-- Cyclic vertex permutation shifting positions by `δ` induces an equivalence of edge sets. -/
private noncomputable def shiftEdgeEquiv (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) :
    ↥(completeGraph V).edgeFinset ≃ ↥(completeGraph V).edgeFinset where
  toFun e := ⟨Sym2.map (shiftVertexPerm P δ) e.1, by
    induction he : e.1 using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (completeGraph V).mem_edgeFinset.mp (he ▸ e.2)
    rw [sym2_map_mk, mem_edgeFinset_completeGraph_iff]
    exact (shiftVertexPerm P δ).injective.ne huv⟩
  invFun e := ⟨Sym2.map (shiftVertexPerm P δ).symm e.1, by
    induction he : e.1 using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (completeGraph V).mem_edgeFinset.mp (he ▸ e.2)
    rw [sym2_map_mk, mem_edgeFinset_completeGraph_iff]
    exact (shiftVertexPerm P δ).symm.injective.ne huv⟩
  left_inv e := Subtype.ext (by
    rcases e with ⟨d, _⟩
    induction d using Sym2.ind with | _ u v =>
    simp)
  right_inv e := Subtype.ext (by
    rcases e with ⟨d, _⟩
    induction d using Sym2.ind with | _ u v =>
    simp)

private lemma shiftEdgeEquiv_apply_val (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) (e : ↥(completeGraph V).edgeFinset) :
    ((shiftEdgeEquiv P δ e : ↥(completeGraph V).edgeFinset) : Sym2 V) =
      Sym2.map (shiftVertexPerm P δ) e.1 := rfl

private noncomputable def shiftNeighborEquiv (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) (n : V) :
    ↥((completeGraph V).neighborFinset n) ≃
      ↥((completeGraph V).neighborFinset (shiftVertexPerm P δ n)) where
  toFun m := ⟨shiftVertexPerm P δ m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
    ((shiftVertexPerm P δ).injective.ne ((completeGraph V).mem_neighborFinset _ _ |>.mp m.2))⟩
  invFun m := ⟨(shiftVertexPerm P δ).symm m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
    (by
      have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
      intro h
      exact hne ((shiftVertexPerm P δ).symm.injective (by simpa using h)))⟩
  left_inv m := Subtype.ext ((shiftVertexPerm P δ).symm_apply_apply m.1)
  right_inv m := Subtype.ext ((shiftVertexPerm P δ).apply_symm_apply m.1)

/-- Query-vector equivalence between server `n` and cyclically shifted server
`shiftVertexPerm P δ n`. -/
noncomputable def shiftQueryEquiv (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) (n : V) :
    (↥((completeGraph V).neighborFinset n) → ZMod 2) ≃
      (↥((completeGraph V).neighborFinset (shiftVertexPerm P δ n)) → ZMod 2) :=
  Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (shiftNeighborEquiv P δ n)

omit [DecidableEq V] in
private lemma shiftIndexEquiv_add (r δ s : Fin (Fintype.card V)) :
    shiftIndexEquiv V ⟨(r.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos r)⟩ s =
      shiftIndexEquiv V δ (shiftIndexEquiv V r s) := by
  ext
  simp only [shiftIndexEquiv_apply_val]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma shiftVertexPerm_symm_apply_completePartEquiv (P : SeqIndepPartition (completeGraph V))
    (δ s : Fin (Fintype.card V)) :
    (shiftVertexPerm P δ).symm (P.completePartEquiv s) =
      P.completePartEquiv ((shiftIndexEquiv V δ).symm s) := by
  simp [shiftVertexPerm]

private lemma shiftIndexEquiv_lt_iff_mod (P : SeqIndepPartition (completeGraph V))
    (r δ : Fin (Fintype.card V)) (u v : V) :
    (shiftPartition P r).partIdx u < (shiftPartition P r).partIdx v ↔
      (shiftPartition P ⟨(r.val + δ.val) % Fintype.card V,
          Nat.mod_lt _ (Fin.pos r)⟩).partIdx (shiftVertexPerm P δ u) <
        (shiftPartition P ⟨(r.val + δ.val) % Fintype.card V,
            Nat.mod_lt _ (Fin.pos r)⟩).partIdx (shiftVertexPerm P δ v) := by
  have hu : u = P.completePartEquiv (P.completePartEquiv.symm u) :=
    (Equiv.apply_symm_apply _ _).symm
  have hv : v = P.completePartEquiv (P.completePartEquiv.symm v) :=
    (Equiv.apply_symm_apply _ _).symm
  let r' : Fin (Fintype.card V) := ⟨(r.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos r)⟩
  have h1 : ((shiftPartition P r').partIdx (shiftVertexPerm P δ u)).val =
      ((shiftPartition P r).partIdx u).val := by
    conv_lhs => rw [hu, shiftVertexPerm_completePartEquiv,
      shiftPartition_partIdx_completePartEquiv_val]
    conv_rhs => rw [hu, shiftPartition_partIdx_completePartEquiv_val]
    exact congrArg Fin.val ((shiftIndexEquiv V r').symm_apply_eq.mpr
      (by rw [shiftIndexEquiv_add, Equiv.apply_symm_apply]))
  have h2 : ((shiftPartition P r').partIdx (shiftVertexPerm P δ v)).val =
      ((shiftPartition P r).partIdx v).val := by
    conv_lhs => rw [hv, shiftVertexPerm_completePartEquiv,
      shiftPartition_partIdx_completePartEquiv_val]
    conv_rhs => rw [hv, shiftPartition_partIdx_completePartEquiv_val]
    exact congrArg Fin.val ((shiftIndexEquiv V r').symm_apply_eq.mpr
      (by rw [shiftIndexEquiv_add, Equiv.apply_symm_apply]))
  rw [Fin.lt_def, Fin.lt_def, h1, h2]

private noncomputable def shiftOutcomeEquiv (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) :
    ShiftOutcome V ≃ ShiftOutcome V where
  toFun x :=
    (⟨shiftEdgeEquiv P δ x.1.desiredEdge,
      fun e ↦ x.1.storedFile ((shiftEdgeEquiv P δ).symm e),
      fun v ↦ x.1.clientCoin ((shiftVertexPerm P δ).symm v)⟩,
     ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩)
  invFun x :=
    (⟨(shiftEdgeEquiv P δ).symm x.1.desiredEdge,
      fun e ↦ x.1.storedFile (shiftEdgeEquiv P δ e),
      fun v ↦ x.1.clientCoin (shiftVertexPerm P δ v)⟩,
     ⟨(x.2.val + (Fintype.card V - δ.val)) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩)
  left_inv x := by
    rcases x with ⟨⟨d, W, c⟩, r⟩
    refine Prod.ext (ProtocolOutcome.ext (Equiv.symm_apply_apply _ _) ?_ ?_)
      (Fin.ext (add_mod_sub_mod r.isLt δ.isLt))
    · funext e; simp
    · funext v; simp
  right_inv x := by
    rcases x with ⟨⟨d, W, c⟩, r⟩
    refine Prod.ext (ProtocolOutcome.ext (Equiv.apply_symm_apply _ _) ?_ ?_)
      (Fin.ext (mod_sub_mod_add r.isLt δ.isLt))
    · funext e; simp
    · funext v; simp

private lemma shiftMeasure_real_singleton_shiftOutcomeEquiv (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (δ : Fin (Fintype.card V)) (x : ShiftOutcome V) :
    (shiftMeasure V p).real {shiftOutcomeEquiv P δ x} = (shiftMeasure V p).real {x} := by
  have hE := edgeFinset_nonempty_completeGraph hN
  rw [shiftMeasure_real_singleton hN hp, shiftMeasure_real_singleton hN hp,
    protocolMeasure_real_singleton hE hp, protocolMeasure_real_singleton hE hp]
  congr 1; congr 1
  exact (Equiv.prod_comp (shiftVertexPerm P δ).symm
    (fun v ↦ if x.1.clientCoin v = 0 then p else 1 - p))

private lemma shiftQuery_shiftOutcomeEquiv (P : SeqIndepPartition (completeGraph V))
    (δ : Fin (Fintype.card V)) (n : V) (x : ShiftOutcome V) :
    shiftQuery P (shiftVertexPerm P δ n) (shiftOutcomeEquiv P δ x) =
      shiftQueryEquiv P δ n (shiftQuery P n x) := by
  ext m
  have hm_eq : (shiftNeighborEquiv P δ n).symm m =
      ⟨(shiftVertexPerm P δ).symm m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
        (by
          have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
          intro h
          exact hne ((shiftVertexPerm P δ).symm.injective (by simpa using h)))⟩ := rfl
  simp only [shiftQueryEquiv, Equiv.piCongrLeft'_apply, shiftQuery_def, query_apply]
  rw [hm_eq]
  change (if (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V,
          Nat.mod_lt _ (Fin.pos δ)⟩).partIdx (shiftVertexPerm P δ n) <
      (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩).partIdx
        m.1 then
      x.1.clientCoin ((shiftVertexPerm P δ).symm (shiftVertexPerm P δ n))
    else
      x.1.clientCoin ((shiftVertexPerm P δ).symm m.1) +
        if ((shiftEdgeEquiv P δ x.1.desiredEdge : ↥(completeGraph V).edgeFinset) : Sym2 V) =
            s(m.1, shiftVertexPerm P δ n) then 1 else 0) = _
  have hlt := shiftIndexEquiv_lt_iff_mod P x.2 δ n ((shiftVertexPerm P δ).symm m.1)
  rw [(shiftVertexPerm P δ).apply_symm_apply] at hlt
  by_cases hcmp : (shiftPartition P x.2).partIdx n <
      (shiftPartition P x.2).partIdx ((shiftVertexPerm P δ).symm m.1)
  · have hcmp' :
        (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩).partIdx
          (shiftVertexPerm P δ n) <
        (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩).partIdx
          m.1 := hlt.mp hcmp
    change (if _ then _ else _) = if _ then _ else _
    simp only [hcmp', hcmp, ↓reduceIte, Equiv.symm_apply_apply]
  · have hcmp' : ¬
        (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩).partIdx
          (shiftVertexPerm P δ n) <
        (shiftPartition P ⟨(x.2.val + δ.val) % Fintype.card V, Nat.mod_lt _ (Fin.pos δ)⟩).partIdx
          m.1 := mt hlt.mpr hcmp
    change (if _ then _ else _) = if _ then _ else _
    simp only [hcmp', hcmp, ↓reduceIte]
    congr 1
    have hed : (Sym2.map (shiftVertexPerm P δ) x.1.desiredEdge.1 =
          s(m.1, shiftVertexPerm P δ n)) ↔
          ((x.1.desiredEdge : Sym2 V) = s((shiftVertexPerm P δ).symm m.1, n)) := by
      rw [show s(m.1, shiftVertexPerm P δ n) =
        s(shiftVertexPerm P δ ((shiftVertexPerm P δ).symm m.1), shiftVertexPerm P δ n) by simp]
      rcases x with ⟨⟨d, W, c⟩, r⟩
      induction d.1 using Sym2.ind with | _ a b =>
      simp only [sym2_map_mk, Sym2.eq_iff, (shiftVertexPerm P δ).injective.eq_iff]
    simp [shiftEdgeEquiv_apply_val, hed]

/-- Server-to-server cyclic symmetry of the joint `(θ, Q_n)` distribution under Protocol 2
(Theorem 4 `thm:shift_leakage`). -/
theorem shiftQuery_eq_map_symmetry (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n₁ n₂ : V) :
    ∃ (eEdge : ↥(completeGraph V).edgeFinset ≃ ↥(completeGraph V).edgeFinset)
      (eQuery : (↥((completeGraph V).neighborFinset n₁) → ZMod 2) ≃
        (↥((completeGraph V).neighborFinset n₂) → ZMod 2)),
      eQuery 0 = 0 ∧
      (∀ e q, (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
        (shiftMeasure V p).real
          {x | shiftDesiredEdge x = eEdge e ∧ shiftQuery P n₂ x = eQuery q}) ∧
      (∀ q, (shiftMeasure V p).real {x | shiftQuery P n₁ x = q} =
        (shiftMeasure V p).real {x | shiftQuery P n₂ x = eQuery q}) := by
  let δ : Fin (Fintype.card V) :=
    ⟨((P.completePartEquiv.symm n₂).val +
        (Fintype.card V - (P.completePartEquiv.symm n₁).val)) % Fintype.card V,
      Nat.mod_lt _ (Fin.pos (P.completePartEquiv.symm n₁))⟩
  have hperm : shiftVertexPerm P δ n₁ = n₂ := by
    have hn₁ : n₁ = P.completePartEquiv (P.completePartEquiv.symm n₁) :=
      (Equiv.apply_symm_apply _ _).symm
    have hn₂ : n₂ = P.completePartEquiv (P.completePartEquiv.symm n₂) :=
      (Equiv.apply_symm_apply _ _).symm
    conv_lhs => rw [hn₁, shiftVertexPerm_completePartEquiv]
    rw [hn₂]
    congr 1; ext
    simp only [shiftIndexEquiv_apply_val, δ]
    have hlt₁ := (P.completePartEquiv.symm n₁).isLt
    have hlt₂ := (P.completePartEquiv.symm n₂).isLt
    rw [Nat.add_mod_mod, add_left_comm,
      Nat.add_sub_cancel' hlt₁.le, Nat.add_mod_right, Nat.mod_eq_of_lt hlt₂]
  suffices hmain : ∀ n₂' : V, shiftVertexPerm P δ n₁ = n₂' →
      ∃ (eEdge : ↥(completeGraph V).edgeFinset ≃ ↥(completeGraph V).edgeFinset)
        (eQuery : (↥((completeGraph V).neighborFinset n₁) → ZMod 2) ≃
          (↥((completeGraph V).neighborFinset n₂') → ZMod 2)),
        eQuery 0 = 0 ∧
        (∀ e q, (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
          (shiftMeasure V p).real
            {x | shiftDesiredEdge x = eEdge e ∧ shiftQuery P n₂' x = eQuery q}) ∧
        (∀ q, (shiftMeasure V p).real {x | shiftQuery P n₁ x = q} =
          (shiftMeasure V p).real {x | shiftQuery P n₂' x = eQuery q}) from hmain n₂ hperm
  rintro _ rfl
  let eEdge := shiftEdgeEquiv P δ
  let eQuery := shiftQueryEquiv P δ n₁
  refine ⟨eEdge, eQuery, ?_, ?_, ?_⟩
  · ext m
    simp [eQuery, shiftQueryEquiv]
  · intro e q
    have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
    have hsum1 : (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
        ∑ x : ShiftOutcome V,
          if shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q then (shiftMeasure V p).real {x}
          else 0 := by
      conv_lhs =>
        rw [show {x : ShiftOutcome V | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
          ((Finset.univ.filter fun x ↦ shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q :
            Finset (ShiftOutcome V)) : Set (ShiftOutcome V)) by ext x; simp]
      rw [Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
      rfl
    have hsum2 : (shiftMeasure V p).real
          {x | shiftDesiredEdge x = eEdge e ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = eQuery q} =
        ∑ x : ShiftOutcome V,
          if shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
              shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q then
            (shiftMeasure V p).real {x}
          else 0 := by
      have hset :
          {x : ShiftOutcome V | shiftDesiredEdge x = eEdge e ∧
              shiftQuery P (shiftVertexPerm P δ n₁) x = eQuery q} =
            ((Finset.univ.filter fun x ↦ shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
                shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q :
              Finset (ShiftOutcome V)) : Set (ShiftOutcome V)) := by
        ext x; simp [eEdge, eQuery]
      rw [hset, Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
      rfl
    rw [hsum1, hsum2]
    conv_rhs => rw [← (shiftOutcomeEquiv P δ).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : shiftDesiredEdge (shiftOutcomeEquiv P δ x) = shiftEdgeEquiv P δ e ↔
        shiftDesiredEdge x = e := by
      change shiftEdgeEquiv P δ x.1.desiredEdge = shiftEdgeEquiv P δ e ↔ x.1.desiredEdge = e
      exact (shiftEdgeEquiv P δ).injective.eq_iff
    have h2 : shiftQuery P (shiftVertexPerm P δ n₁) (shiftOutcomeEquiv P δ x) =
          shiftQueryEquiv P δ n₁ q ↔ shiftQuery P n₁ x = q := by
      rw [shiftQuery_shiftOutcomeEquiv]
      exact (shiftQueryEquiv P δ n₁).injective.eq_iff
    rw [shiftMeasure_real_singleton_shiftOutcomeEquiv hN P hp δ x, if_ctx_congr
      (and_congr h1 h2).symm (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · intro q
    have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
    have hpart1 : {x : ShiftOutcome V | shiftQuery P n₁ x = q} =
        ⋃ e : ↥(completeGraph V).edgeFinset,
          {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} := by ext x; simp
    have hpart2 : {x : ShiftOutcome V | shiftQuery P (shiftVertexPerm P δ n₁) x = eQuery q} =
        ⋃ e : ↥(completeGraph V).edgeFinset,
          {x | shiftDesiredEdge x = e ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q} := by
      ext x; simp [eQuery]
    have hdisj1 : Pairwise fun e₁ e₂ : ↥(completeGraph V).edgeFinset ↦
        Disjoint {x : ShiftOutcome V | shiftDesiredEdge x = e₁ ∧ shiftQuery P n₁ x = q}
          {x | shiftDesiredEdge x = e₂ ∧ shiftQuery P n₁ x = q} := fun e₁ e₂ hne ↦
      Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
    have hdisj2 : Pairwise fun e₁ e₂ : ↥(completeGraph V).edgeFinset ↦
        Disjoint {x : ShiftOutcome V | shiftDesiredEdge x = e₁ ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q}
          {x | shiftDesiredEdge x = e₂ ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q} := fun e₁ e₂ hne ↦
      Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
    rw [hpart1, hpart2, Measure.real, Measure.real,
      measure_iUnion hdisj1 fun _ ↦ .of_discrete, measure_iUnion hdisj2 fun _ ↦ .of_discrete,
      tsum_fintype, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    conv_rhs => rw [← (shiftEdgeEquiv P δ).sum_comp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsum1 : (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
        ∑ x : ShiftOutcome V,
          if shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q then (shiftMeasure V p).real {x}
          else 0 := by
      conv_lhs =>
        rw [show {x : ShiftOutcome V | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
          ((Finset.univ.filter fun x ↦ shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q :
            Finset (ShiftOutcome V)) : Set (ShiftOutcome V)) by ext x; simp]
      rw [Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
      rfl
    have hsum2 : (shiftMeasure V p).real
          {x | shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q} =
        ∑ x : ShiftOutcome V,
          if shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
              shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q then
            (shiftMeasure V p).real {x}
          else 0 := by
      conv_lhs =>
        rw [show {x : ShiftOutcome V | shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
            shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q} =
          ((Finset.univ.filter fun x ↦ shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
              shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q :
            Finset (ShiftOutcome V)) : Set (ShiftOutcome V)) by ext x; simp]
      rw [Measure.real, ← sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
      rfl
    change (shiftMeasure V p).real {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} =
      (shiftMeasure V p).real {x | shiftDesiredEdge x = shiftEdgeEquiv P δ e ∧
        shiftQuery P (shiftVertexPerm P δ n₁) x = shiftQueryEquiv P δ n₁ q}
    rw [hsum1, hsum2]
    conv_rhs => rw [← (shiftOutcomeEquiv P δ).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : shiftDesiredEdge (shiftOutcomeEquiv P δ x) = shiftEdgeEquiv P δ e ↔
        shiftDesiredEdge x = e :=
      (shiftEdgeEquiv P δ).injective.eq_iff
    have h2 : shiftQuery P (shiftVertexPerm P δ n₁) (shiftOutcomeEquiv P δ x) =
          shiftQueryEquiv P δ n₁ q ↔ shiftQuery P n₁ x = q := by
      rw [shiftQuery_shiftOutcomeEquiv]
      exact (shiftQueryEquiv P δ n₁).injective.eq_iff
    rw [shiftMeasure_real_singleton_shiftOutcomeEquiv hN P hp δ x, if_ctx_congr
      (and_congr h1 h2).symm (fun _ ↦ rfl) (fun _ ↦ rfl)]

/-- Theorem 4 (`thm:shift_leakage`): every server has identical mutual information leakage under
Protocol 2. -/
theorem shiftMILeakage_eq_of_mem (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n₁ n₂ : V) :
    shiftMILeakage P p n₁ = shiftMILeakage P p n₂ := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  obtain ⟨eEdge, eQuery, _, hjoint, _⟩ := shiftQuery_eq_map_symmetry hN P hp n₁ n₂
  rw [shiftMILeakage_eq_mutualInfo_query hN P hp n₁, shiftMILeakage_eq_mutualInfo_query hN P hp n₂]
  congr 1
  have hcomp :
      ((shiftMeasure V p).map fun x ↦ (shiftDesiredEdge x, shiftQuery P n₁ x)).map
          (Prod.map eEdge eQuery) =
        (shiftMeasure V p).map fun x ↦ (shiftDesiredEdge x, shiftQuery P n₂ x) := by
    rw [Measure.map_map (Measurable.of_discrete.prodMap Measurable.of_discrete)
      Measurable.of_discrete]
    refine Measure.ext_of_singleton fun ⟨e', q'⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := eEdge.surjective e'
    obtain ⟨q, rfl⟩ := eQuery.surjective q'
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    change ((shiftMeasure V p).map
        (Prod.map eEdge eQuery ∘ fun x ↦ (shiftDesiredEdge x, shiftQuery P n₁ x))).real
          {(eEdge e, eQuery q)} =
      ((shiftMeasure V p).map fun x ↦ (shiftDesiredEdge x, shiftQuery P n₂ x)).real
          {(eEdge e, eQuery q)}
    rw [Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre1 : (Prod.map eEdge eQuery ∘ fun x ↦ (shiftDesiredEdge x, shiftQuery P n₁ x)) ⁻¹'
          {(eEdge e, eQuery q)} =
        {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} := by
      ext x
      simp [Prod.ext_iff, eEdge.injective.eq_iff, eQuery.injective.eq_iff]
    have hpre2 : (fun x ↦ (shiftDesiredEdge x, shiftQuery P n₂ x)) ⁻¹' {(eEdge e, eQuery q)} =
        {x | shiftDesiredEdge x = eEdge e ∧ shiftQuery P n₂ x = eQuery q} := by
      ext x; simp [Prod.ext_iff]
    rw [hpre1, hpre2]
    exact hjoint e q
  have hmi1 :
      (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
        (↥((completeGraph V).neighborFinset n₁) → ZMod 2) (ShiftOutcome V)
        ⊤ inferInstance inferInstance shiftDesiredEdge
        (shiftQuery P n₁) (shiftMeasure V p)) =
      (@InformationTheory.mutualInfoRV ↥(completeGraph V).edgeFinset
        (↥((completeGraph V).neighborFinset n₂) → ZMod 2) (ShiftOutcome V)
        ⊤ inferInstance inferInstance shiftDesiredEdge
        (shiftQuery P n₂) (shiftMeasure V p)) := by
    refine le_antisymm ?_ ?_
    · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
      have hback :
          ((shiftMeasure V p).map fun x ↦ (shiftDesiredEdge x, shiftQuery P n₁ x)) =
            ((shiftMeasure V p).map fun x ↦ (shiftDesiredEdge x, shiftQuery P n₂ x)).map
              (Prod.map eEdge.symm eQuery.symm) := by
        rw [← hcomp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        have hid : (Prod.map eEdge.symm eQuery.symm ∘ Prod.map eEdge eQuery) = id := by
          ext ⟨e, q⟩ <;> simp
        rw [hid, Measure.map_id]
      conv_lhs => rw [hback]
      exact InformationTheory.mutualInfo_map_prodMap_le _ Measurable.of_discrete
        Measurable.of_discrete
    · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def, ← hcomp]
      exact InformationTheory.mutualInfo_map_prodMap_le _ Measurable.of_discrete
        Measurable.of_discrete
  rw [hmi1]

/-- Theorem 4 (`thm:shift_leakage`): every server has identical maximal leakage under Protocol 2.
-/
theorem shiftMaxLeakage_eq_of_mem (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n₁ n₂ : V) :
    shiftMaxLeakage P p n₁ = shiftMaxLeakage P p n₂ := by
  let _ : MeasurableSpace ↥(completeGraph V).edgeFinset := ⊤
  have _ : MeasurableSingletonClass ↥(completeGraph V).edgeFinset := ⟨fun _ ↦ trivial⟩
  have hE := edgeFinset_nonempty_completeGraph hN
  have : Nonempty ↥(completeGraph V).edgeFinset := Finset.Nonempty.to_subtype hE
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  obtain ⟨eEdge, eQuery, _, hjoint, _⟩ := shiftQuery_eq_map_symmetry hN P hp n₁ n₂
  rw [shiftMaxLeakage_def, shiftMaxLeakage_def,
    InformationTheory.maximalLeakageRV_def, InformationTheory.maximalLeakageRV_def,
    InformationTheory.maximalLeakageRVSum_eq_sum_sup',
    InformationTheory.maximalLeakageRVSum_eq_sum_sup']
  congr 1; congr 1
  rw [← eQuery.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) (Finset.sup'_le _ _ fun e' _ ↦ ?_)
  · have hpre1 : shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n₁ ⁻¹' {q} =
        {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} := rfl
    have hpre2 : shiftDesiredEdge ⁻¹' {eEdge e} ∩ shiftQuery P n₂ ⁻¹' {eQuery q} =
        {x | shiftDesiredEdge x = eEdge e ∧ shiftQuery P n₂ x = eQuery q} := rfl
    rw [hpre1, hjoint e q, shiftDesiredEdge_prob hN hp e, ← shiftDesiredEdge_prob hN hp (eEdge e)]
    exact Finset.le_sup' (fun e' : ↥(completeGraph V).edgeFinset ↦
      if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e'}) = 0 then 0
      else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e'} ∩ shiftQuery P n₂ ⁻¹' {eQuery q}) /
        (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e'})) (Finset.mem_univ (eEdge e))
  · obtain ⟨e, rfl⟩ := eEdge.surjective e'
    have hpre1 : shiftDesiredEdge ⁻¹' {e} ∩ shiftQuery P n₁ ⁻¹' {q} =
        {x | shiftDesiredEdge x = e ∧ shiftQuery P n₁ x = q} := rfl
    have hpre2 : shiftDesiredEdge ⁻¹' {eEdge e} ∩ shiftQuery P n₂ ⁻¹' {eQuery q} =
        {x | shiftDesiredEdge x = eEdge e ∧ shiftQuery P n₂ x = eQuery q} := rfl
    rw [hpre2, ← hjoint e q, shiftDesiredEdge_prob hN hp (eEdge e), ← shiftDesiredEdge_prob hN hp e]
    exact Finset.le_sup' (fun e₀ : ↥(completeGraph V).edgeFinset ↦
      if (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e₀}) = 0 then 0
      else (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e₀} ∩ shiftQuery P n₁ ⁻¹' {q}) /
        (shiftMeasure V p).real (shiftDesiredEdge ⁻¹' {e₀})) (Finset.mem_univ e)

private lemma condEntropyBits_shiftResponse_eq_prob_ne_zero (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    InformationTheory.condEntropyRVReal (shiftResponse P n) (shiftQuery P n)
        (shiftMeasure V p) / Real.log 2 =
      (shiftMeasure V p).real {x | shiftQuery P n x ≠ 0} := by
  classical
  have : IsProbabilityMeasure (shiftMeasure V p) := isProbabilityMeasure_shiftMeasure hN hp
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  have hterm : ∀ q : ↥((completeGraph V).neighborFinset n) → ZMod 2,
      (∑ a : ZMod 2,
        ((shiftMeasure V p).map fun x ↦ (shiftResponse P n x, shiftQuery P n x)).real {(a, q)} *
          Real.log
            (((shiftMeasure V p).map fun x ↦ (shiftResponse P n x, shiftQuery P n x)).snd.real {q} /
              ((shiftMeasure V p).map fun x ↦ (shiftResponse P n x, shiftQuery P n x)).real
                {(a, q)})) =
      (if q = 0 then 0 else (shiftMeasure V p).real {x | shiftQuery P n x = q}) * Real.log 2 := by
    intro q
    simp_rw [map_pair_real_singleton, map_snd_real_singleton,
      prob_shiftQuery_shiftResponse hN P hp n q]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hq0 : q = 0
    · subst hq0
      rw [sum_zmod2]
      simp only [↓reduceIte, h10, mul_one, mul_zero, zero_mul, add_zero]
      by_cases hμ : (shiftMeasure V p).real {x | shiftQuery P n x = 0} = 0
      · simp [hμ]
      · rw [div_self hμ, Real.log_one, mul_zero]
    · simp only [hq0, ↓reduceIte]
      rw [sum_zmod2]
      by_cases hμ : (shiftMeasure V p).real {x | shiftQuery P n x = q} = 0
      · simp [hμ]
      · have hdiv : (shiftMeasure V p).real {x | shiftQuery P n x = q} /
            ((shiftMeasure V p).real {x | shiftQuery P n x = q} * (1 / 2)) = 2 := by
          field_simp [hμ]
        rw [hdiv]; ring
  simp_rw [hterm, ← Finset.sum_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hpart : {x : ShiftOutcome V | shiftQuery P n x ≠ 0} =
      ⋃ q ∈ ({q : ↥((completeGraph V).neighborFinset n) → ZMod 2 | q ≠ 0} :
        Finset (↥((completeGraph V).neighborFinset n) → ZMod 2)),
        {x | shiftQuery P n x = q} := by ext x; simp
  have hdisj : Set.Pairwise
      (({q : ↥((completeGraph V).neighborFinset n) → ZMod 2 | q ≠ 0} :
        Finset (↥((completeGraph V).neighborFinset n) → ZMod 2)) :
        Set (↥((completeGraph V).neighborFinset n) → ZMod 2))
      (fun q₁ q₂ ↦ Disjoint {x : ShiftOutcome V | shiftQuery P n x = q₁}
        {x | shiftQuery P n x = q₂}) := fun q₁ _ q₂ _ hne ↦
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpart, Measure.real, measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q = 0 <;> simp [hq, Measure.real]

/-- Expected total download invariance (Theorem 4 `thm:shift_leakage`): Protocol 2 achieves the
exact same expected download (and rate) as Protocol 1 on `completeGraph V`. -/
theorem shiftExpectedDownload_eq (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    shiftExpectedDownload P p = expectedDownload P p := by
  have hE := edgeFinset_nonempty_completeGraph hN
  rw [shiftExpectedDownload_def, expectedDownload_eq_sum_prob_query_ne_zero P hE hp]
  simp_rw [condEntropyBits_shiftResponse_eq_prob_ne_zero hN P hp]
  have hterm : ∀ n : V,
      (shiftMeasure V p).real {x | shiftQuery P n x ≠ 0} =
        (Fintype.card V : ℝ)⁻¹ * ∑ s : Fin (Fintype.card V),
          (protocolMeasure (completeGraph V) p).real
            {ω | query P (P.completePartEquiv s) ω ≠ 0} := by
    intro n
    rw [shiftMeasure_real_eq_sum_avg hN hp, ← (shiftPosEquiv P n).sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let n₀ := P.completePartEquiv s
    let δ : Fin (Fintype.card V) :=
      ⟨((P.completePartEquiv.symm n).val + (Fintype.card V - s.val)) % Fintype.card V,
        Nat.mod_lt _ (Fin.pos s)⟩
    have hperm : shiftVertexPerm P δ n₀ = n := by
      rw [show n₀ = P.completePartEquiv s from rfl, shiftVertexPerm_completePartEquiv]
      conv_rhs => rw [← P.completePartEquiv.apply_symm_apply n]
      congr 1; ext
      simp only [shiftIndexEquiv_apply_val, δ]
      rw [Nat.add_mod_mod, add_left_comm,
        Nat.add_sub_cancel' s.isLt.le, Nat.add_mod_right,
        Nat.mod_eq_of_lt (P.completePartEquiv.symm n).isLt]
    have hperm' : shiftVertexPerm P δ n₀ = n := hperm
    have : IsProbabilityMeasure (protocolMeasure (completeGraph V) p) :=
      isProbabilityMeasure_protocolMeasure hE hp
    let φ : ProtocolOutcome (completeGraph V) ≃ ProtocolOutcome (completeGraph V) :=
      { toFun := fun ω ↦
          ⟨shiftEdgeEquiv P δ ω.desiredEdge,
           fun e ↦ ω.storedFile ((shiftEdgeEquiv P δ).symm e),
           fun v ↦ ω.clientCoin ((shiftVertexPerm P δ).symm v)⟩
        invFun := fun ω ↦
          ⟨(shiftEdgeEquiv P δ).symm ω.desiredEdge,
           fun e ↦ ω.storedFile (shiftEdgeEquiv P δ e),
           fun v ↦ ω.clientCoin (shiftVertexPerm P δ v)⟩
        left_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.symm_apply_apply _ _)
          (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
        right_inv := fun ⟨d, W, c⟩ ↦ ProtocolOutcome.ext (Equiv.apply_symm_apply _ _)
          (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
    have hmeas : ∀ ω : ProtocolOutcome (completeGraph V),
        (protocolMeasure (completeGraph V) p).real {φ ω} =
          (protocolMeasure (completeGraph V) p).real {ω} := fun ω ↦ by
      have hprod : (∏ v : V, if (φ ω).clientCoin v = 0 then p else 1 - p) =
          ∏ v : V, if ω.clientCoin v = 0 then p else 1 - p :=
        Equiv.prod_comp (shiftVertexPerm P δ).symm
          (fun v ↦ if ω.clientCoin v = 0 then p else 1 - p)
      rw [protocolMeasure_real_singleton hE hp, protocolMeasure_real_singleton hE hp, hprod]
    have hgoal : ∀ n₁ : V, shiftVertexPerm P δ n₀ = n₁ →
        (protocolMeasure (completeGraph V) p).real
            {ω | query (shiftPartition P (rOfPos P n₁ s)) n₁ ω ≠ 0} =
          (protocolMeasure (completeGraph V) p).real {ω | query P n₀ ω ≠ 0} := by
      rintro _ rfl
      have h0 : ∀ ω : ProtocolOutcome (completeGraph V),
          query (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s))
              (shiftVertexPerm P δ n₀) (φ ω) ≠ 0 ↔ query P n₀ ω ≠ 0 := by
        intro ω
        suffices hq : query (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s))
            (shiftVertexPerm P δ n₀) (φ ω) = shiftQueryEquiv P δ n₀ (query P n₀ ω) by
          rw [hq]
          exact not_congr (by
            constructor
            · intro h; ext m
              have hm := congrFun h (shiftNeighborEquiv P δ n₀ m)
              simpa [shiftQueryEquiv] using hm
            · intro h; rw [h]; ext m; simp [shiftQueryEquiv])
        ext m
        have hm_eq : (shiftNeighborEquiv P δ n₀).symm m =
            ⟨(shiftVertexPerm P δ).symm m.1, ((completeGraph V).mem_neighborFinset _ _).mpr
              (by
                have hne := (completeGraph V).mem_neighborFinset _ _ |>.mp m.2
                intro h
                exact hne ((shiftVertexPerm P δ).symm.injective (by simpa using h)))⟩ := rfl
        simp only [shiftQueryEquiv, Equiv.piCongrLeft'_apply, query_apply]
        rw [hm_eq]
        change (if (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx
              (shiftVertexPerm P δ n₀) <
            (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx m.1 then
            ω.clientCoin ((shiftVertexPerm P δ).symm (shiftVertexPerm P δ n₀))
          else
            ω.clientCoin ((shiftVertexPerm P δ).symm m.1) +
              if ((shiftEdgeEquiv P δ ω.desiredEdge : ↥(completeGraph V).edgeFinset) : Sym2 V) =
                  s(m.1, shiftVertexPerm P δ n₀) then 1 else 0) = _
        have hlt : (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx
              (shiftVertexPerm P δ n₀) <
            (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx m.1 ↔
            P.partIdx n₀ < P.partIdx ((shiftVertexPerm P δ).symm m.1) := by
          have hr_eq : (rOfPos P (shiftVertexPerm P δ n₀) s).val =
              ((shiftIndexEquiv V δ (P.completePartEquiv.symm n₀)).val +
                (Fintype.card V - s.val)) % Fintype.card V := by
            simp only [rOfPos, shiftVertexPerm_completePartEquiv, n₀, Equiv.symm_apply_apply]
          have hm_idx :
              ((shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx m.1).val =
                (P.partIdx ((shiftVertexPerm P δ).symm m.1)).val := by
            have hm_v : m.1 = P.completePartEquiv (P.completePartEquiv.symm m.1) :=
              (Equiv.apply_symm_apply _ _).symm
            conv_lhs => rw [shiftPartition_partIdx_val, hr_eq]
            have hsym_v : ((shiftVertexPerm P δ).symm m.1) =
                P.completePartEquiv
                  ((shiftIndexEquiv V δ).symm (P.completePartEquiv.symm m.1)) := by
              conv_lhs => rw [hm_v, shiftVertexPerm_symm_apply_completePartEquiv]
            rw [hsym_v, P.partIdx_completePartEquiv, shiftIndexEquiv_symm_apply_val]
            simp only [shiftIndexEquiv_apply_val, n₀, Equiv.symm_apply_apply]
            have hsr : ((s.val + δ.val) % Fintype.card V + (Fintype.card V - s.val)) %
                Fintype.card V = δ.val := by
              rw [add_comm s.val δ.val]
              exact add_mod_sub_mod δ.isLt s.isLt
            change ((P.completePartEquiv.symm m.1).val + (Fintype.card V -
                ((s.val + δ.val) % Fintype.card V + (Fintype.card V - s.val)) % Fintype.card V)) %
                  Fintype.card V =
                ((P.completePartEquiv.symm m.1).val + (Fintype.card V - δ.val)) % Fintype.card V
            rw [hsr]
          rw [Fin.lt_def, Fin.lt_def, shiftPartition_partIdx_rOfPos, hm_idx,
            show (P.partIdx n₀).val = s.val from P.partIdx_completePartEquiv s]
        by_cases hcmp : P.partIdx n₀ < P.partIdx ((shiftVertexPerm P δ).symm m.1)
        · have hcmp' := hlt.mpr hcmp
          change (if _ then _ else _) = if _ then _ else _
          simp only [hcmp', hcmp, ↓reduceIte, Equiv.symm_apply_apply]
        · have hcmp' : ¬ (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx
              (shiftVertexPerm P δ n₀) <
              (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s)).partIdx m.1 := mt hlt.mp hcmp
          change (if _ then _ else _) = if _ then _ else _
          simp only [hcmp', hcmp, ↓reduceIte]
          congr 1
          have hed : (Sym2.map (shiftVertexPerm P δ) ω.desiredEdge.1 =
                s(m.1, shiftVertexPerm P δ n₀)) ↔
                ((ω.desiredEdge : Sym2 V) = s((shiftVertexPerm P δ).symm m.1, n₀)) := by
            rw [show s(m.1, shiftVertexPerm P δ n₀) =
              s(shiftVertexPerm P δ ((shiftVertexPerm P δ).symm m.1),
                shiftVertexPerm P δ n₀) by simp]
            rcases ω with ⟨d, W, c⟩
            induction d.1 using Sym2.ind with | _ a b =>
            simp only [sym2_map_mk, Sym2.eq_iff, (shiftVertexPerm P δ).injective.eq_iff]
          simp [shiftEdgeEquiv_apply_val, hed]
      change (protocolMeasure (completeGraph V) p).real
          {ω | query (shiftPartition P (rOfPos P (shiftVertexPerm P δ n₀) s))
            (shiftVertexPerm P δ n₀) ω ≠ 0} =
        (protocolMeasure (completeGraph V) p).real {ω | query P n₀ ω ≠ 0}
      rw [protocolMeasure_real_eq_sum hE hp, protocolMeasure_real_eq_sum hE hp, ← φ.sum_comp]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [hmeas ω]
      exact if_ctx_congr (h0 ω) (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact hgoal n hperm'
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  exact P.completePartEquiv.sum_comp (fun v ↦
    (protocolMeasure (completeGraph V) p).real {ω | query P v ω ≠ 0})

/-- Rate invariance (`thm:shift_leakage`): Protocol 2 achieves the exact same rate as Protocol 1 on
`completeGraph V`, and equals `1 / completeDownloadFormula (Fintype.card V) p` for
`p ∈ [1/2, 1]`. -/
theorem shiftRate_eq (hN : 2 ≤ Fintype.card V) (P : SeqIndepPartition (completeGraph V))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    shiftRate P p = rate P p := by
  rw [shiftRate_def, rate_def, shiftExpectedDownload_eq hN P hp]

theorem shiftExpectedDownload_eq_completeDownloadFormula (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    shiftExpectedDownload P p = completeDownloadFormula (Fintype.card V) p := by
  rw [shiftExpectedDownload_eq hN P ⟨by linarith [hp.1], hp.2⟩,
    expectedDownload_completeGraph hN P hp]

theorem shiftRate_eq_complete (hN : 2 ≤ Fintype.card V)
    (P : SeqIndepPartition (completeGraph V)) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    shiftRate P p = 1 / completeDownloadFormula (Fintype.card V) p := by
  rw [shiftRate_eq hN P ⟨by linarith [hp.1], hp.2⟩, rate_completeGraph hN P hp]

end MixtureAndSymmetry

end Papers.arxiv_2607_21014
