module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.CalculusAdmissibility
public import Papers.arxiv_2606_03484.CompTree
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup

/-!
# Proof and Counter-Model Extraction from Linearized Proof-Search

This module formalizes proof extraction from successful runs of the linearized Gödel–Löb
proof-search procedure `prove`, counter-model extraction from failed runs via pruned computation
subtrees and tree-sequent composition of stable line-sequent leaves, and syntactic decision
biconditionals under standard Lean axioms. Worked proof-search and counter-model examples are
formalized in `Papers.arxiv_2606_03484.ExtractionExamples`.

## Main declarations

- `Papers.arxiv_2606_03484.CompTreeNode.extractProof`,
  `Papers.arxiv_2606_03484.extractProofOfProve`,
  `Papers.arxiv_2606_03484.exists_lineLike_endActive_proof_of_prove_eq_true`, and
  `Papers.arxiv_2606_03484.isValid_of_prove_eq_true`: pruning of `true`-labeled computation
  trees into line-like, end-active $\mathsf{CSGL}$ proofs and soundness transfer.
- `Papers.arxiv_2606_03484.PrunedFalseTree`,
  `Papers.arxiv_2606_03484.CompTreeNode.pruneFalse`,
  `Papers.arxiv_2606_03484.composedStableSequent`,
  `Papers.arxiv_2606_03484.extractedCounterModel`,
  `Papers.arxiv_2606_03484.extractedCounterModel_truth_refutation`,
  `Papers.arxiv_2606_03484.not_models_extractedCounterModel`,
  `Papers.arxiv_2606_03484.exists_countermodel_of_prove_eq_false`, and
  `Papers.arxiv_2606_03484.not_isValid_of_prove_eq_false`: pruning of `false`-labeled
  computation trees, sequent composition $S^* = S_1 \odot \cdots \odot S_n$ of stable leaves,
  extracted finite $\mathsf{GL}$-counter-model on $\mathsf{Lab}(S^*)$, and refutation of $\varphi$.
- `Papers.arxiv_2606_03484.prove_initSequent_eq_true_iff_isValid`,
  `Papers.arxiv_2606_03484.prove_initSequent_eq_false_iff_not_isValid`,
  `Papers.arxiv_2606_03484.isValid_iff_nonempty_csglProof_initSequent`, and
  `Papers.arxiv_2606_03484.isValid_iff_exists_lineLike_endActive_csglProof`: syntactic decision
  biconditionals and completeness on initial input sequents.

## Source correspondence

- `sec-proof-search.tex` and
  `sec-appendix.tex`: `CompTreeNode.extractProof`,
  `extractProofOfProve`, `exists_lineLike_endActive_proof_of_prove_eq_true`,
  `isValidUniv_of_prove_eq_true`, and `isValid_of_prove_eq_true`.
- `sec-proof-search.tex`:
  `PrunedFalseTree`, `CompTreeNode.pruneFalse`, `composedStableSequent`,
  `extractedCounterModel`, `extractedCounterModel_truth_refutation`,
  `not_satisfies_extractedCounterModel_root`, `not_models_extractedCounterModel`,
  `exists_countermodel_of_prove_eq_false`, `exists_glModel_zero_not_models_of_prove_eq_false`,
  `not_isValid_of_prove_eq_false`, `prove_initSequent_eq_true_iff_isValid`,
  `prove_initSequent_eq_false_iff_not_isValid`, `isValid_iff_nonempty_csglProof_initSequent`, and
  `isValid_iff_exists_lineLike_endActive_csglProof`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

universe u v w

section ProofExtraction

private def castCSGLProof {Atm : Type u} {Lab : Type v} {S₁ S₂ : TreeSequent Atm Lab}
    (h : S₁ = S₂) (d : CSGLProof S₁) : CSGLProof S₂ :=
  h ▸ d

private lemma castCSGLProof_isLineLike {Atm : Type u} {Lab : Type v}
    {S₁ S₂ : TreeSequent Atm Lab} (h : S₁ = S₂) (d : CSGLProof S₁) :
    (castCSGLProof h d).IsLineLike ↔ d.IsLineLike := by
  subst h; rfl

private lemma castCSGLProof_isEndActive {Atm : Type u} {Lab : Type v}
    {S₁ S₂ : TreeSequent Atm Lab} (h : S₁ = S₂) (d : CSGLProof S₁) :
    (castCSGLProof h d).IsEndActive ↔ d.IsEndActive := by
  subst h; rfl

private noncomputable def proofOfLeafInitial {Atm : Type u} {Lab : Type v}
    {S : TreeSequent Atm Lab} (hSL : S.IsLine) (hLI : S.IsLeafInitial) :
    { d : CSGLProof S // d.IsLineLike ∧ d.IsEndActive } := by
  classical
  let x := hLI.choose
  have hx : S.IsLeaf x := hLI.choose_spec.1
  have hcases := hLI.choose_spec.2
  by_cases h1 : ∃ p : Atm, (x, .var p) ∈ S.ant ∧ (x, .var p) ∈ S.con
  · exact ⟨.id1 x h1.choose h1.choose_spec.1 h1.choose_spec.2, hSL, hx⟩
  · by_cases h2 : ∃ φ : Formula Atm, (x, φ.box) ∈ S.ant ∧ (x, φ.box) ∈ S.con
    · exact ⟨.id2 x h2.choose h2.choose_spec.1 h2.choose_spec.2, hSL, hx⟩
    · have hbot : (x, .bot) ∈ S.ant := by
        rcases hcases with h | h | hbot
        · exact False.elim (h1 h)
        · exact False.elim (h2 h)
        · exact hbot
      exact ⟨.botL x hbot, hSL, hx⟩

/-- Prunes any valid, line-like, end-active computation tree node whose Boolean valuation is
`true` into a line-like, end-active $\mathsf{CSGL}$ proof of its root sequent, selecting the
first succeeding premise at each $\Box_{\mathsf{DB}}$ application to form a $\Box\mathsf{R}$
inference. -/
noncomputable def CompTreeNode.extractProof {Atm : Type u} {Lab : Type v} :
    (t : CompTreeNode Atm Lab) → t.IsValid → t.IsLineLike → t.IsEndActive → t.val = true →
    { d : CSGLProof t.seq // d.IsLineLike ∧ d.IsEndActive }
  | .node S .haltInit b cs, _, hL, hEA, _ =>
      proofOfLeafInitial (hL (.node S .haltInit b cs) (.refl _))
        (hEA (.node S .haltInit b cs) (.refl _))
  | .node S .haltStable b cs, ht, _, _, hb =>
      False.elim (Bool.noConfusion
        (hb.symm.trans ((CompTreeNode.isValid_node_iff S .haltStable b cs).mp ht).2.1))
  | .node S (.impL x φ ψ) b [c₁, c₂], ht, hL, hEA, hb => by
      classical
      have hm_all := (CompTreeNode.isValid_node_iff S (.impL x φ ψ) b [c₁, c₂]).mp ht
      have hm := hm_all.1
      have hb_step := hm_all.2.1
      have hcs_valid := hm_all.2.2
      have hroot_EA := hEA (.node S (.impL x φ ψ) b [c₁, c₂]) (.refl _)
      have hb_and : b = (c₁.val && c₂.val) := by
        obtain ⟨_, _, heq, hb'⟩ := hb_step
        cases heq
        exact hb'
      have hb₁₂ : c₁.val = true ∧ c₂.val = true := by simpa using hb_and.symm.trans hb
      have hb₁ : c₁.val = true := hb₁₂.1
      have hb₂ : c₂.val = true := hb₁₂.2
      have hmem : (x, φ.imp ψ) ∈ S.ant := hm.2.2.1
      have hcs_seq := hm.2.2.2.2.2
      have hc₁ : c₁ ∈ [c₁, c₂] := List.mem_cons_self
      have hc₂ : c₂ ∈ [c₁, c₂] := List.mem_cons_of_mem _ List.mem_cons_self
      have hseq₁ : c₁.seq = S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ :=
        (List.cons.inj hcs_seq).1
      have hseq₂ : c₂.seq = S.insertCon x (S.mem_labels_of_mem_ant hmem) φ :=
        List.singleton_injective (List.cons.inj hcs_seq).2
      let r₁ := c₁.extractProof (hcs_valid c₁ hc₁) (fun u hu ↦ hL u (.child hc₁ hu))
        (fun u hu ↦ hEA u (.child hc₁ hu)) hb₁
      let r₂ := c₂.extractProof (hcs_valid c₂ hc₂) (fun u hu ↦ hL u (.child hc₂ hu))
        (fun u hu ↦ hEA u (.child hc₂ hu)) hb₂
      let d₁ := castCSGLProof hseq₁ r₁.1
      let d₂ := castCSGLProof hseq₂ r₂.1
      have hd₁L : d₁.IsLineLike := (castCSGLProof_isLineLike hseq₁ r₁.1).mpr r₁.2.1
      have hd₂L : d₂.IsLineLike := (castCSGLProof_isLineLike hseq₂ r₂.1).mpr r₂.2.1
      have hd₁E : d₁.IsEndActive := (castCSGLProof_isEndActive hseq₁ r₁.1).mpr r₁.2.2
      have hd₂E : d₂.IsEndActive := (castCSGLProof_isEndActive hseq₂ r₂.1).mpr r₂.2.2
      exact ⟨CSGLProof.impL_cum hmem d₁ d₂,
        CSGLProof.isLineLike_impL_cum hmem hd₁L hd₂L,
        CSGLProof.isEndActive_impL_cum hmem hroot_EA hd₁E hd₂E⟩
  | .node S (.impL x φ ψ) b [], ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, _, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.impL x φ ψ) b []).mp ht).2.1
        nomatch heq)
  | .node S (.impL x φ ψ) b [_], ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, _, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.impL x φ ψ) b _).mp ht).2.1
        nomatch heq)
  | .node S (.impL x φ ψ) b (_ :: _ :: _ :: _), ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, _, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.impL x φ ψ) b _).mp ht).2.1
        nomatch heq)
  | .node S (.impR x φ ψ) b [c], ht, hL, hEA, hb => by
      classical
      have hm_all := (CompTreeNode.isValid_node_iff S (.impR x φ ψ) b [c]).mp ht
      have hm := hm_all.1
      have hb_step := hm_all.2.1
      have hcs_valid := hm_all.2.2
      have hroot_EA := hEA (.node S (.impR x φ ψ) b [c]) (.refl _)
      have hb_c : b = c.val := by
        obtain ⟨_, heq, hb'⟩ := hb_step
        cases heq
        exact hb'
      have hc : c ∈ [c] := List.mem_cons_self
      have hmem : (x, φ.imp ψ) ∈ S.con := hm.2.2.1
      have hcs_seq := hm.2.2.2.2
      have hseq : c.seq = (S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
          (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ :=
        List.singleton_injective hcs_seq
      let r₁ := c.extractProof (hcs_valid c hc) (fun u hu ↦ hL u (.child hc hu))
        (fun u hu ↦ hEA u (.child hc hu)) (hb_c.symm.trans hb)
      let d₁ := castCSGLProof hseq r₁.1
      have hd₁L : d₁.IsLineLike := (castCSGLProof_isLineLike hseq r₁.1).mpr r₁.2.1
      have hd₁E : d₁.IsEndActive := (castCSGLProof_isEndActive hseq r₁.1).mpr r₁.2.2
      exact ⟨CSGLProof.impR_cum hmem d₁,
        CSGLProof.isLineLike_impR_cum hmem hd₁L,
        CSGLProof.isEndActive_impR_cum hmem hroot_EA hd₁E⟩
  | .node S (.impR x φ ψ) b [], ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.impR x φ ψ) b []).mp ht).2.1
        nomatch heq)
  | .node S (.impR x φ ψ) b (_ :: _ :: _), ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.impR x φ ψ) b _).mp ht).2.1
        nomatch heq)
  | .node S (.box4L x y φ) b [c], ht, hL, hEA, hb => by
      classical
      have hm_all := (CompTreeNode.isValid_node_iff S (.box4L x y φ) b [c]).mp ht
      have hm := hm_all.1
      have hb_step := hm_all.2.1
      have hcs_valid := hm_all.2.2
      have hroot_EA := hEA (.node S (.box4L x y φ) b [c]) (.refl _)
      have hb_c : b = c.val := by
        obtain ⟨_, heq, hb'⟩ := hb_step
        cases heq
        exact hb'
      have hc : c ∈ [c] := List.mem_cons_self
      have hant : (x, φ.box) ∈ S.ant := hm.2.2.1
      have hrel : (x, y) ∈ S.rel := hm.2.2.2.1
      have hcs_seq := hm.2.2.2.2.2
      let S_mid := S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box
      have hrel_mid : (x, y) ∈ S_mid.rel := hrel
      have hant_mid : (x, φ.box) ∈ S_mid.ant := subset_insertForm y φ.box S.ant hant
      have hseq : c.seq = S_mid.insertAnt y (S_mid.snd_mem_labels_of_mem_rel hrel_mid) φ :=
        List.singleton_injective hcs_seq
      let r₁ := c.extractProof (hcs_valid c hc) (fun u hu ↦ hL u (.child hc hu))
        (fun u hu ↦ hEA u (.child hc hu)) (hb_c.symm.trans hb)
      let d₁ := castCSGLProof hseq r₁.1
      have hd₁L : d₁.IsLineLike := (castCSGLProof_isLineLike hseq r₁.1).mpr r₁.2.1
      have hd₁E : d₁.IsEndActive := (castCSGLProof_isEndActive hseq r₁.1).mpr r₁.2.2
      have hyLeaf_mid : S_mid.IsLeaf y :=
        (S.isLeaf_insertAnt_iff y _ φ.box).mpr hroot_EA
      let d_mid := CSGLProof.boxL_cum hrel_mid hant_mid d₁
      have hmidL : d_mid.IsLineLike := CSGLProof.isLineLike_boxL_cum hrel_mid hant_mid hd₁L
      have hmidE : d_mid.IsEndActive :=
        CSGLProof.isEndActive_boxL_cum hrel_mid hant_mid hyLeaf_mid hd₁E
      exact ⟨CSGLProof.fourL_cum hrel hant d_mid,
        CSGLProof.isLineLike_fourL_cum hrel hant hmidL,
        CSGLProof.isEndActive_fourL_cum hrel hant hroot_EA hmidE⟩
  | .node S (.box4L x y φ) b [], ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.box4L x y φ) b []).mp ht).2.1
        nomatch heq)
  | .node S (.box4L x y φ) b (_ :: _ :: _), ht, _, _, _ =>
      False.elim (by
        obtain ⟨_, heq, _⟩ := ((CompTreeNode.isValid_node_iff S (.box4L x y φ) b _).mp ht).2.1
        nomatch heq)
  | .node S (.boxDB targets) b cs, ht, hL, hEA, hb => by
      classical
      have hm_all := (CompTreeNode.isValid_node_iff S (.boxDB targets) b cs).mp ht
      have hm := hm_all.1
      have hb_step := hm_all.2.1
      have hcs_valid := hm_all.2.2
      have hS_line : S.IsLine := hL (.node S (.boxDB targets) b cs) (.refl _)
      have hany : cs.any (fun c ↦ c.val) = true := hb_step.symm.trans hb
      let i := cs.findIdx fun c ↦ c.val
      have hi : i < cs.length := List.findIdx_lt_length_of_exists (List.any_eq_true.mp hany)
      have hval_i : (cs[i]'hi).val = true := List.findIdx_getElem (w := hi)
      have hc : cs[i]'hi ∈ cs := List.getElem_mem hi
      have ht_prop := hm.2.2.2.2.1
      have heq := hm.2.2.2.2.2.2.1
      have hidx := hm.2.2.2.2.2.2.2
      have hi' : i < targets.length := by rw [← heq, List.length_map]; exact hi
      let t_i := targets[i]'hi'
      have ht_i := ht_prop t_i (List.getElem_mem hi')
      have hcon : (t_i.1, t_i.2.1.box) ∈ S.con := ht_i.2.1
      have hy : t_i.2.2 ∉ S.labels := ht_i.2.2
      have hci : (cs.map CompTreeNode.seq)[i]'(by rw [heq]; exact hi') =
          S.extendBoxDB t_i.1 t_i.2.2 (S.mem_labels_of_mem_con hcon) hy t_i.2.1 := by
        obtain ⟨_, _, hci'⟩ := hidx i hi'
        exact hci'
      have hseq : (cs[i]'hi).seq =
          S.extendBoxDB t_i.1 t_i.2.2 (S.mem_labels_of_mem_con hcon) hy t_i.2.1 := by
        have hseq_map : (cs[i]'hi).seq = (cs.map CompTreeNode.seq)[i]'(by simpa using hi) := by
          simp
        exact hseq_map.trans hci
      let r₁ := (cs[i]'hi).extractProof (hcs_valid _ hc) (fun u hu ↦ hL u (.child hc hu))
        (fun u hu ↦ hEA u (.child hc hu)) hval_i
      let d₁ := castCSGLProof hseq r₁.1
      have hd₁L : d₁.IsLineLike := (castCSGLProof_isLineLike hseq r₁.1).mpr r₁.2.1
      have hd₁E : d₁.IsEndActive := (castCSGLProof_isEndActive hseq r₁.1).mpr r₁.2.2
      exact ⟨CSGLProof.boxR_cum hcon hy d₁,
        CSGLProof.isLineLike_boxR_cum hcon hy hS_line hd₁L,
        CSGLProof.isEndActive_boxR_cum hcon hy hd₁E⟩
termination_by t => sizeOf t
decreasing_by
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc) (by simp [CompTreeNode.node.sizeOf_spec])

/-- Extracts a line-like, end-active $\mathsf{CSGL}$ proof of $\vdash x : \varphi$ from the
canonical computation tree $\mathcal{T}(x : \varphi)$ whenever `prove` returns `true`. -/
noncomputable def extractProofOfProve {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = true) :
    CSGLProof (TreeSequent.initSequent x φ) :=
  castCSGLProof (seq_computationTree x φ)
    ((computationTree x φ).tree.extractProof (computationTree x φ).valid
      (computationTree_isLineLike x φ) (computationTree_isEndActive x φ)
      ((val_computationTree_eq_prove x φ).trans h)).1

/-- The proof extracted by `extractProofOfProve` is line-like. -/
theorem extractProofOfProve_isLineLike {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = true) :
    (extractProofOfProve x φ h).IsLineLike := by
  let r := (computationTree x φ).tree.extractProof (computationTree x φ).valid
    (computationTree_isLineLike x φ) (computationTree_isEndActive x φ)
    ((val_computationTree_eq_prove x φ).trans h)
  exact (castCSGLProof_isLineLike (seq_computationTree x φ) r.1).mpr r.2.1

/-- The proof extracted by `extractProofOfProve` is end-active. -/
theorem extractProofOfProve_isEndActive {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = true) :
    (extractProofOfProve x φ h).IsEndActive := by
  let r := (computationTree x φ).tree.extractProof (computationTree x φ).valid
    (computationTree_isLineLike x φ) (computationTree_isEndActive x φ)
    ((val_computationTree_eq_prove x φ).trans h)
  exact (castCSGLProof_isEndActive (seq_computationTree x φ) r.1).mpr r.2.2

/-- If $\mathsf{prove}(\vdash x : \varphi) = \mathsf{true}$, then $\vdash x : \varphi$ admits a
line-like, end-active proof in $\mathsf{CSGL}$. -/
theorem exists_lineLike_endActive_proof_of_prove_eq_true {Atm : Type u} {Lab : Type v}
    [Infinite Lab] (x : Lab) (φ : Formula Atm)
    (h : prove (TreeSequent.initSequent x φ) = true) :
    ∃ d : CSGLProof (TreeSequent.initSequent x φ), d.IsLineLike ∧ d.IsEndActive :=
  ⟨extractProofOfProve x φ h,
    extractProofOfProve_isLineLike x φ h, extractProofOfProve_isEndActive x φ h⟩

/-- Universe-polymorphic validity of $\varphi$ when $\mathsf{prove}(\vdash x : \varphi) =
\mathsf{true}$. -/
theorem isValidUniv_of_prove_eq_true {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = true) :
    Formula.IsValidUniv.{u, w} φ :=
  (TreeSequent.isValidUniv_initSequent_iff x φ).mp
    (extractProofOfProve x φ h).isValidUniv

/-- If $\mathsf{prove}(\vdash x : \varphi) = \mathsf{true}$, then $\varphi$ is valid in all
$\mathsf{GL}$-models. -/
theorem isValid_of_prove_eq_true {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = true) :
    φ.IsValid :=
  (isValidUniv_of_prove_eq_true.{u, v, 0} x φ h).isValid

end ProofExtraction

section CounterModelExtraction

/-- Pruned computation subtree $(\mathcal{V}', \mathcal{E}')$ obtained from a failed computation
tree by retaining unary premises, a single failing premise at binary $\to\mathsf{L}$ nodes, and
all premises at $\Box_{\mathsf{DB}}$ nodes. -/
inductive PrunedFalseTree (Atm : Type u) (Lab : Type v) : Type (max u v)
  | mk (orig : CompTreeNode Atm Lab) (children : List (PrunedFalseTree Atm Lab))

namespace PrunedFalseTree

variable {Atm : Type u} {Lab : Type v}

/-- Original computation-tree node stored at the root of a `PrunedFalseTree`. -/
@[expose] def orig : PrunedFalseTree Atm Lab → CompTreeNode Atm Lab
  | .mk u _ => u

/-- Child subtrees of a `PrunedFalseTree`. -/
@[expose] def children : PrunedFalseTree Atm Lab → List (PrunedFalseTree Atm Lab)
  | .mk _ cs => cs

mutual

/-- Pre-order list of tree sequents in $(\mathcal{V}', \mathcal{E}')$. -/
@[expose] def toList : PrunedFalseTree Atm Lab → List (TreeSequent Atm Lab)
  | .mk u cs => u.seq :: toListChildren cs

/-- Pre-order list of tree sequents across a list of child `PrunedFalseTree`s. -/
@[expose] def toListChildren : List (PrunedFalseTree Atm Lab) → List (TreeSequent Atm Lab)
  | [] => []
  | c :: cs => toList c ++ toListChildren cs

end

mutual

/-- Leaves of $(\mathcal{V}', \mathcal{E}')$, collecting all terminal `CompTreeNode`s. -/
@[expose] def stableLeaves : PrunedFalseTree Atm Lab → List (CompTreeNode Atm Lab)
  | .mk u [] => [u]
  | .mk _ (c :: cs) => stableLeaves c ++ stableLeavesChildren cs

/-- Leaves across a list of child `PrunedFalseTree`s. -/
@[expose] def stableLeavesChildren :
    List (PrunedFalseTree Atm Lab) → List (CompTreeNode Atm Lab)
  | [] => []
  | c :: cs => stableLeaves c ++ stableLeavesChildren cs

end

/-- Root node accessor for `PrunedFalseTree.mk`. -/
@[simp] theorem orig_mk (u : CompTreeNode Atm Lab) (cs : List (PrunedFalseTree Atm Lab)) :
    (mk u cs).orig = u := rfl

/-- Children accessor for `PrunedFalseTree.mk`. -/
@[simp] theorem children_mk (u : CompTreeNode Atm Lab) (cs : List (PrunedFalseTree Atm Lab)) :
    (mk u cs).children = cs := rfl

/-- Leaf singleton reduction for a childless `PrunedFalseTree`. -/
@[simp] theorem stableLeaves_nil (u : CompTreeNode Atm Lab) : (mk u []).stableLeaves = [u] := rfl

private lemma stableLeavesChildren_eq_flatMap :
    ∀ cs : List (PrunedFalseTree Atm Lab), stableLeavesChildren cs = cs.flatMap stableLeaves
  | [] => rfl
  | c :: cs => by
      change c.stableLeaves ++ stableLeavesChildren cs = c.stableLeaves ++ cs.flatMap stableLeaves
      rw [stableLeavesChildren_eq_flatMap cs]

/-- Recursive leaf concatenation for a branching `PrunedFalseTree`. -/
@[simp] theorem stableLeaves_cons (u : CompTreeNode Atm Lab) (c : PrunedFalseTree Atm Lab)
    (cs : List (PrunedFalseTree Atm Lab)) :
    (mk u (c :: cs)).stableLeaves = (c :: cs).flatMap stableLeaves := by
  change c.stableLeaves ++ stableLeavesChildren cs = c.stableLeaves ++ cs.flatMap stableLeaves
  rw [stableLeavesChildren_eq_flatMap cs]

/-- Every `PrunedFalseTree` has at least one leaf node. -/
theorem stableLeaves_ne_nil : ∀ pt : PrunedFalseTree Atm Lab, pt.stableLeaves ≠ []
  | .mk _ [] => List.cons_ne_nil _ _
  | .mk _ (c :: cs) => by
      change c.stableLeaves ++ stableLeavesChildren cs ≠ []
      exact List.append_ne_nil_of_left_ne_nil (stableLeaves_ne_nil c) _

end PrunedFalseTree

/-- Prunes a computation tree node root-first by keeping unary premises, selecting a single
`false`-labeled premise at binary $\to\mathsf{L}$ steps, and retaining all premises at
$\Box_{\mathsf{DB}}$ steps. -/
def CompTreeNode.pruneFalse {Atm : Type u} {Lab : Type v} :
    CompTreeNode Atm Lab → PrunedFalseTree Atm Lab
  | .node S (.impL x φ ψ) b (c₁ :: c₂ :: rest) =>
      if c₁.val = false then
        .mk (.node S (.impL x φ ψ) b (c₁ :: c₂ :: rest)) [c₁.pruneFalse]
      else
        .mk (.node S (.impL x φ ψ) b (c₁ :: c₂ :: rest)) [c₂.pruneFalse]
  | .node S r b cs =>
      .mk (.node S r b cs) (cs.map CompTreeNode.pruneFalse)
termination_by t => sizeOf t
decreasing_by
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · simp [CompTreeNode.node.sizeOf_spec]; omega
  · exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (by assumption))
      (by simp [CompTreeNode.node.sizeOf_spec])

private inductive PruneFalseCases {Atm : Type u} {Lab : Type v} (t : CompTreeNode Atm Lab) : Prop
  | leaf (hStab : t.seq.IsStable) (hL : t.pruneFalse.stableLeaves = [t])
  | unary (c : CompTreeNode Atm Lab) (hc : c ∈ t.children) (hf : c.val = false)
      (hrel : c.seq.rel = t.seq.rel) (hL : t.pruneFalse.stableLeaves = c.pruneFalse.stableLeaves)
  | boxDB (targets : List (Lab × Formula Atm × Lab)) (cs : List (CompTreeNode Atm Lab))
      (hteq : t = .node t.seq (.boxDB targets) false cs) (hne : cs ≠ [])
      (hall : ∀ c ∈ cs, c.val = false)
      (hL : t.pruneFalse.stableLeaves = cs.flatMap fun c ↦ c.pruneFalse.stableLeaves)

private lemma pruneFalse_cases {Atm : Type u} {Lab : Type v} {t : CompTreeNode Atm Lab}
    (ht : t.IsValid) (hf : t.val = false) : PruneFalseCases t := by
  cases t with
  | node S r b cs =>
      change b = false at hf
      subst hf
      obtain ⟨hm, hb_step, -⟩ := (CompTreeNode.isValid_node_iff S r false cs).mp ht
      cases r with
      | haltInit => exact False.elim (Bool.noConfusion hb_step)
      | haltStable =>
          have hcs_nil : cs = [] := List.map_eq_nil_iff.mp hm.2
          subst hcs_nil
          exact .leaf hm.1 (by simp [CompTreeNode.pruneFalse])
      | impL x φ ψ =>
          obtain ⟨c₁, c₂, rfl, hb_and⟩ := hb_step
          obtain ⟨-, -, hmem, -, -, hcs_seq⟩ := hm
          by_cases hc₁ : c₁.val = false
          · have hseq₁ : c₁.seq = S.insertAnt x (S.mem_labels_of_mem_ant hmem) ψ :=
              (List.cons.inj hcs_seq).1
            refine .unary c₁ List.mem_cons_self hc₁
              (by rw [hseq₁, TreeSequent.rel_insertAnt]; rfl) ?_
            simp [CompTreeNode.pruneFalse, hc₁]
          · have hc₁_t : c₁.val = true := Bool.eq_true_of_not_eq_false hc₁
            have hc₂ : c₂.val = false := by simpa [hc₁_t] using hb_and.symm
            have hseq₂ : c₂.seq = S.insertCon x (S.mem_labels_of_mem_ant hmem) φ :=
              List.singleton_injective (List.cons.inj hcs_seq).2
            refine .unary c₂ (List.mem_cons_of_mem _ List.mem_cons_self) hc₂
              (by rw [hseq₂, TreeSequent.rel_insertCon]; rfl) ?_
            simp [CompTreeNode.pruneFalse, hc₁]
      | impR x φ ψ =>
          obtain ⟨c, rfl, hb_c⟩ := hb_step
          obtain ⟨-, -, hmem, -, hcs_seq⟩ := hm
          have hseq : c.seq = (S.insertAnt x (S.mem_labels_of_mem_con hmem) φ).insertCon x
              (by rw [TreeSequent.labels_insertAnt]; exact S.mem_labels_of_mem_con hmem) ψ :=
            List.singleton_injective hcs_seq
          refine .unary c List.mem_cons_self hb_c.symm
            (by rw [hseq, TreeSequent.rel_insertCon, TreeSequent.rel_insertAnt]; rfl) ?_
          simp [CompTreeNode.pruneFalse]
      | box4L x y φ =>
          obtain ⟨c, rfl, hb_c⟩ := hb_step
          obtain ⟨-, -, _, hrel, -, hcs_seq⟩ := hm
          have hseq : c.seq = (S.insertAnt y (S.snd_mem_labels_of_mem_rel hrel) φ.box).insertAnt y
              (by rw [TreeSequent.labels_insertAnt]; exact S.snd_mem_labels_of_mem_rel hrel) φ :=
            List.singleton_injective hcs_seq
          refine .unary c List.mem_cons_self hb_c.symm
            (by rw [hseq, TreeSequent.rel_insertAnt, TreeSequent.rel_insertAnt]; rfl) ?_
          simp [CompTreeNode.pruneFalse]
      | boxDB targets =>
          obtain ⟨hSat, hNoStab, -, -, -, hComplete, heq, -⟩ := hm
          obtain ⟨⟨x, φ⟩, hmem_t⟩ :=
            S.leafBoxTargets_nonempty_of_isSaturated_not_isStable hSat hNoStab
          obtain ⟨hxLeaf, hcon⟩ := TreeSequent.mem_leafBoxTargets_iff.mp hmem_t
          obtain ⟨y, hy⟩ := hComplete x φ hxLeaf hcon
          have ht_ne : targets ≠ [] := List.ne_nil_of_mem hy
          have hcs_ne : cs ≠ [] := by
            intro hnil; rw [hnil, List.map_nil, List.length_nil] at heq
            exact ht_ne (List.length_eq_zero_iff.mp heq.symm)
          have hall : ∀ c ∈ cs, c.val = false :=
            fun c hc ↦ Bool.eq_false_iff.mpr (List.any_eq_false.mp hb_step.symm c hc)
          cases cs with
          | nil => exact False.elim (hcs_ne rfl)
          | cons c₀ cs' =>
              refine .boxDB targets (c₀ :: cs') rfl (List.cons_ne_nil _ _) hall ?_
              simp [CompTreeNode.pruneFalse, List.flatMap_map]

private lemma sizeOf_lt_of_mem_children {Atm : Type u} {Lab : Type v}
    {t c : CompTreeNode Atm Lab} (hc : c ∈ t.children) : sizeOf c < sizeOf t := by
  cases t with
  | node _ _ _ cs =>
      change c ∈ cs at hc
      exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc)
        (by simp [CompTreeNode.node.sizeOf_spec])

private lemma sizeOf_lt_of_boxDB_child {Atm : Type u} {Lab : Type v}
    {t c : CompTreeNode Atm Lab} {targets : List (Lab × Formula Atm × Lab)}
    {cs : List (CompTreeNode Atm Lab)} (hteq : t = .node t.seq (.boxDB targets) false cs)
    (hc : c ∈ cs) : sizeOf c < sizeOf t := by
  rw [hteq]
  exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc)
    (by simp [CompTreeNode.node.sizeOf_spec])

private lemma mem_stableLeaves_props {Atm : Type u} {Lab : Type v} {t : CompTreeNode Atm Lab}
    (ht : t.IsValid) (hf : t.val = false) :
    ∀ u ∈ t.pruneFalse.stableLeaves, CompTreeNode.Subtree u t ∧ u.seq.IsStable := by
  intro u hu
  rcases pruneFalse_cases ht hf with ⟨hStab, hL⟩ | ⟨c, hc, hcf, _, hL⟩ |
      ⟨targets, cs, hteq, _, hall, hL⟩
  · rw [hL, List.mem_singleton] at hu; subst hu; exact ⟨.refl _, hStab⟩
  · rw [hL] at hu
    have hc_sub : CompTreeNode.Subtree c t := by
      cases t with | node _ _ _ _ => exact .child hc (.refl _)
    obtain ⟨hus, hStab⟩ := mem_stableLeaves_props (ht.subtree hc_sub) hcf u hu
    exact ⟨hus.trans hc_sub, hStab⟩
  · rw [hL, List.mem_flatMap] at hu
    obtain ⟨c, hc, huc⟩ := hu
    have hc_sub : CompTreeNode.Subtree c t := hteq ▸ .child hc (.refl _)
    obtain ⟨hus, hStab⟩ := mem_stableLeaves_props (ht.subtree hc_sub) (hall c hc) u huc
    exact ⟨hus.trans hc_sub, hStab⟩
termination_by sizeOf t
decreasing_by
  · exact sizeOf_lt_of_mem_children hc
  · exact sizeOf_lt_of_boxDB_child hteq hc

private noncomputable def falseLeavesUnionRel {Atm : Type u} {Lab : Type v}
    (t : CompTreeNode Atm Lab) : Finset (Lab × Lab) := by
  classical
  exact TreeSequent.biUnionRel t.pruneFalse.stableLeaves.toFinset fun u ↦ u.seq.rel

private lemma mem_falseLeavesUnionRel_iff {Atm : Type u} {Lab : Type v}
    {t : CompTreeNode Atm Lab} {e : Lab × Lab} :
    e ∈ falseLeavesUnionRel t ↔ ∃ u ∈ t.pruneFalse.stableLeaves, e ∈ u.seq.rel := by
  classical
  change e ∈ TreeSequent.biUnionRel t.pruneFalse.stableLeaves.toFinset _ ↔ _
  simp

private lemma edge_snd_notMem_of_notMem_parent_rel {Atm : Type u} {Lab : Type v}
    {S U : TreeSequent Atm Lab} (hsub : S.rel ⊆ U.rel) (hroot : U.root = S.root)
    {a b : Lab} (habU : (a, b) ∈ U.rel) (habS : (a, b) ∉ S.rel) :
    b ∉ S.labels := by
  intro hbS
  by_cases hbr : b = S.root
  · exact U.not_mem_rel_root a (hroot ▸ hbr ▸ habU)
  · have hSne : S.rel.Nonempty := by
      by_contra hemp
      exact hbr (Finset.mem_singleton.mp
        (S.labels_eq_singleton_root_of_empty (Finset.not_nonempty_iff_eq_empty.mp hemp) ▸ hbS))
    have hb_rel : b ∈ relLabels S.rel := (S.labels_eq_relLabels_of_nonempty hSne) ▸ hbS
    have hb_ne_rootS : b ≠ S.isRelTree_rel.root hSne := S.root_eq_of_nonempty hSne ▸ hbr
    obtain ⟨p₀, hp₀, _⟩ := S.isRelTree_rel.existsUnique_parent hSne hb_rel hb_ne_rootS
    have hUne : U.rel.Nonempty := ⟨(a, b), habU⟩
    have hb_ne_rootU : b ≠ U.isRelTree_rel.root hUne := by
      rw [← U.root_eq_of_nonempty hUne, hroot]; exact hbr
    obtain ⟨_, _, huniqU⟩ :=
      U.isRelTree_rel.existsUnique_parent hUne (snd_mem_relLabels habU) hb_ne_rootU
    have hap : a = p₀ := (huniqU a habU).trans (huniqU p₀ (hsub hp₀)).symm
    exact habS (hap ▸ hp₀)

private lemma falseLeavesUnionRel_rooted_walks {Atm : Type u} {Lab : Type v}
    {t : CompTreeNode Atm Lab} (ht : t.IsValid) (hGF : t.IsGloballyFresh) (hf : t.val = false) :
    ∀ v ∈ relLabels (falseLeavesUnionRel t),
      ∃! p : List Lab, IsRelWalk (falseLeavesUnionRel t) t.seq.root v p := by
  rcases pruneFalse_cases ht hf with ⟨_, hL⟩ | ⟨c, hc, hcf, _, hL⟩ |
      ⟨targets, cs, hteq, hcs_ne, hall, hL⟩
  · intro v hv
    have hTeq : falseLeavesUnionRel t = t.seq.rel := by
      ext e; simp [mem_falseLeavesUnionRel_iff, hL]
    rw [hTeq] at hv ⊢
    exact t.seq.existsUnique_walk_from_root (TreeSequent.mem_labels_iff.mpr (Or.inl hv))
  · have hc_sub : CompTreeNode.Subtree c t := by
      cases t with | node _ _ _ _ => exact .child hc (.refl _)
    have hTeq : falseLeavesUnionRel t = falseLeavesUnionRel c := by
      ext e; simp [mem_falseLeavesUnionRel_iff, hL]
    rw [hTeq, ← ht.root_eq hc_sub]
    exact falseLeavesUnionRel_rooted_walks (ht.subtree hc_sub) (hGF.subtree hc_sub) hcf
  · set S := t.seq
    have ht_node : (CompTreeNode.node S (.boxDB targets) false cs).IsValid := hteq ▸ ht
    have hGF_node : (CompTreeNode.node S (.boxDB targets) false cs).IsGloballyFresh := hteq ▸ hGF
    obtain ⟨hGF_sib, hGF_ch⟩ := (CompTreeNode.isGloballyFresh_node_iff _ _ _ _).mp hGF_node
    have hc_sub : ∀ {c}, c ∈ cs → CompTreeNode.Subtree c t :=
      fun hc ↦ hteq ▸ .child hc (.refl _)
    have hih : ∀ (i : ℕ) (hi : i < cs.length),
        ∀ v ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)),
          ∃! p : List Lab, IsRelWalk (falseLeavesUnionRel (cs[i]'hi)) S.root v p := by
      intro i hi
      have hcmem : cs[i]'hi ∈ cs := List.getElem_mem hi
      have hroot_i : (cs[i]'hi).seq.root = S.root := ht.root_eq (hc_sub hcmem)
      simpa only [hroot_i] using falseLeavesUnionRel_rooted_walks
        (ht.subtree (hc_sub hcmem)) (hGF_ch _ hcmem) (hall _ hcmem)
    have hT_iff : ∀ {e}, e ∈ falseLeavesUnionRel t ↔
        ∃ (i : ℕ) (hi : i < cs.length), e ∈ falseLeavesUnionRel (cs[i]'hi) := by
      intro e
      simp only [mem_falseLeavesUnionRel_iff, hL, List.mem_flatMap]
      refine ⟨fun ⟨u, ⟨c, hc, huc⟩, he⟩ ↦ ?_, fun ⟨i, hi, u, hu, he'⟩ ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact ⟨i, hi, u, huc, he⟩
      · exact ⟨u, ⟨cs[i]'hi, List.getElem_mem hi, hu⟩, he'⟩
    have hS_sub_Ti : ∀ (i : ℕ) (hi : i < cs.length), S.rel ⊆ falseLeavesUnionRel (cs[i]'hi) := by
      intro i hi e he
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (cs[i]'hi).pruneFalse.stableLeaves_ne_nil
      have hus := (mem_stableLeaves_props (ht.subtree (hc_sub (List.getElem_mem hi)))
        (hall _ (List.getElem_mem hi)) u hu).1
      exact mem_falseLeavesUnionRel_iff.mpr
        ⟨u, hu, (ht.rel_ant_con_subset (hus.trans (hc_sub (List.getElem_mem hi)))).1 he⟩
    have hTi_sub_T : ∀ (i : ℕ) (hi : i < cs.length),
        falseLeavesUnionRel (cs[i]'hi) ⊆ falseLeavesUnionRel t :=
      fun i hi _ he ↦ hT_iff.mpr ⟨i, hi, he⟩
    have hmem_labels_of_relTi : ∀ {i : ℕ} (hi : i < cs.length) {z : Lab},
        z ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)) →
        ∃ u, CompTreeNode.Subtree u (cs[i]'hi) ∧ z ∈ u.seq.labels := by
      intro i hi z hz
      rcases mem_relLabels_iff.mp hz with ⟨w, hzw | hwz⟩
      · obtain ⟨u, hu, he⟩ := mem_falseLeavesUnionRel_iff.mp hzw
        exact ⟨u, (mem_stableLeaves_props (ht.subtree (hc_sub (List.getElem_mem hi)))
          (hall _ (List.getElem_mem hi)) u hu).1, u.seq.fst_mem_labels_of_mem_rel he⟩
      · obtain ⟨u, hu, he⟩ := mem_falseLeavesUnionRel_iff.mp hwz
        exact ⟨u, (mem_stableLeaves_props (ht.subtree (hc_sub (List.getElem_mem hi)))
          (hall _ (List.getElem_mem hi)) u hu).1, u.seq.snd_mem_labels_of_mem_rel he⟩
    have hdisj : ∀ {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) {z : Lab},
        z ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)) →
        z ∈ relLabels (falseLeavesUnionRel (cs[j]'hj)) → z ∉ S.labels → i = j := by
      intro i j hi hj z hzi hzj hzS
      by_contra hne
      obtain ⟨u₁, hu₁, hz₁⟩ := hmem_labels_of_relTi hi hzi
      obtain ⟨u₂, hu₂, hz₂⟩ := hmem_labels_of_relTi hj hzj
      exact hzS (hGF_sib i j hi hj hne u₁ u₂ hu₁ hu₂ z hz₁ hz₂)
    have hedge_new : ∀ {i : ℕ} (hi : i < cs.length) {a b : Lab},
        (a, b) ∈ falseLeavesUnionRel (cs[i]'hi) → (a, b) ∉ S.rel →
        b ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)) ∧ b ∉ S.labels := by
      intro i hi a b hab habS
      obtain ⟨u, hu, habu⟩ := mem_falseLeavesUnionRel_iff.mp hab
      have hu_sub : CompTreeNode.Subtree u t :=
        ((mem_stableLeaves_props (ht.subtree (hc_sub (List.getElem_mem hi)))
          (hall _ (List.getElem_mem hi)) u hu).1).trans (hc_sub (List.getElem_mem hi))
      obtain ⟨hrel_sub, -, -, hroot_eq⟩ := ht.rel_ant_con_subset hu_sub
      exact ⟨snd_mem_relLabels hab,
        edge_snd_notMem_of_notMem_parent_rel hrel_sub hroot_eq habu habS⟩
    have htrap_step : ∀ {j : ℕ} (hj : j < cs.length) {a b : Lab},
        a ∈ relLabels (falseLeavesUnionRel (cs[j]'hj)) → a ∉ S.labels →
        (a, b) ∈ falseLeavesUnionRel t →
        (a, b) ∈ falseLeavesUnionRel (cs[j]'hj) ∧
          b ∈ relLabels (falseLeavesUnionRel (cs[j]'hj)) ∧ b ∉ S.labels := by
      intro j hj a b ha_j ha_notS hab
      obtain ⟨m, hm, hab_m⟩ := hT_iff.mp hab
      have hmj : j = m := hdisj hj hm ha_j (fst_mem_relLabels hab_m) ha_notS
      subst hmj
      have hab_notS : (a, b) ∉ S.rel := fun hS ↦ ha_notS (S.fst_mem_labels_of_mem_rel hS)
      exact ⟨hab_m, hedge_new hj hab_m hab_notS⟩
    have htrap_walk : ∀ {j : ℕ} (hj : j < cs.length) {u v : Lab} {q : List Lab},
        IsRelWalk (falseLeavesUnionRel t) u v q →
        u ∈ relLabels (falseLeavesUnionRel (cs[j]'hj)) → u ∉ S.labels →
        v ∈ relLabels (falseLeavesUnionRel (cs[j]'hj)) ∧ v ∉ S.labels := by
      intro j hj u v q hq hu_j hu_notS
      induction hq with
      | nil => exact ⟨hu_j, hu_notS⟩
      | cons hab _ ih =>
          obtain ⟨_, hb_j, hb_notS⟩ := htrap_step hj hu_j hu_notS hab
          exact ih hb_j hb_notS
    have hwalk_S : ∀ {u v : Lab} {q : List Lab},
        IsRelWalk (falseLeavesUnionRel t) u v q → v ∈ S.labels → IsRelWalk S.rel u v q := by
      intro u v q hq hvS
      induction hq with
      | nil u => exact .nil u
      | @cons a b _ _ hab hq' ih =>
          by_cases habS : (a, b) ∈ S.rel
          · exact .cons habS (ih hvS)
          · obtain ⟨m, hm, hab_m⟩ := hT_iff.mp hab
            obtain ⟨hb_m, hb_notS⟩ := hedge_new hm hab_m habS
            exact False.elim ((htrap_walk hm hq' hb_m hb_notS).2 hvS)
    have hwalk_Ti : ∀ {i : ℕ} (hi : i < cs.length) {u v : Lab} {q : List Lab},
        IsRelWalk (falseLeavesUnionRel t) u v q →
        v ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)) → v ∉ S.labels →
        IsRelWalk (falseLeavesUnionRel (cs[i]'hi)) u v q := by
      intro i hi u v q hq hv_i hv_notS
      induction hq with
      | nil u => exact .nil u
      | @cons a b _ _ hab hq' ih =>
          by_cases hab_i : (a, b) ∈ falseLeavesUnionRel (cs[i]'hi)
          · exact .cons hab_i (ih hv_i hv_notS)
          · have hab_notS : (a, b) ∉ S.rel := fun hS ↦ hab_i (hS_sub_Ti i hi hS)
            obtain ⟨j, hj, hab_j⟩ := hT_iff.mp hab
            obtain ⟨hb_j, hb_notS⟩ := hedge_new hj hab_j hab_notS
            obtain ⟨hv_j, _⟩ := htrap_walk hj hq' hb_j hb_notS
            have hij : i = j := hdisj hi hj hv_i hv_j hv_notS
            subst hij
            exact False.elim (hab_i hab_j)
    have hlen_pos : 0 < cs.length := List.length_pos_iff.mpr hcs_ne
    intro v hv
    by_cases hvS : v ∈ S.labels
    · obtain ⟨p, hp, hp_uniq⟩ := S.existsUnique_walk_from_root hvS
      exact ⟨p, hp.mono ((hS_sub_Ti 0 hlen_pos).trans (hTi_sub_T 0 hlen_pos)),
        fun q hq ↦ hp_uniq q (hwalk_S hq hvS)⟩
    · have hv_ex : ∃ (i : ℕ) (hi : i < cs.length),
          v ∈ relLabels (falseLeavesUnionRel (cs[i]'hi)) := by
        rcases mem_relLabels_iff.mp hv with ⟨w, hvw | hwv⟩
        · obtain ⟨i, hi, he⟩ := hT_iff.mp hvw; exact ⟨i, hi, fst_mem_relLabels he⟩
        · obtain ⟨i, hi, he⟩ := hT_iff.mp hwv; exact ⟨i, hi, snd_mem_relLabels he⟩
      obtain ⟨i, hi, hv_i⟩ := hv_ex
      obtain ⟨p, hp, hp_uniq⟩ := hih i hi v hv_i
      exact ⟨p, hp.mono (hTi_sub_T i hi), fun q hq ↦ hp_uniq q (hwalk_Ti hi hq hv_i hvS)⟩
termination_by sizeOf t
decreasing_by
  · exact sizeOf_lt_of_mem_children hc
  · exact sizeOf_lt_of_boxDB_child hteq hcmem

private lemma falseLeaves_slice_coherent {Atm : Type u} {Lab : Type v} {t : CompTreeNode Atm Lab}
    (ht : t.IsValid) (hL : t.IsLineLike) (hEA : t.IsEndActive) (hGF : t.IsGloballyFresh)
    (hf : t.val = false) :
    ∀ u₁ ∈ t.pruneFalse.stableLeaves, ∀ u₂ ∈ t.pruneFalse.stableLeaves,
      ∀ y ∈ u₂.seq.labels, ∀ χ : Formula Atm,
        ((y, χ) ∈ u₁.seq.ant → (y, χ) ∈ u₂.seq.ant) ∧
          ((y, χ) ∈ u₁.seq.con → (y, χ) ∈ u₂.seq.con) := by
  rcases pruneFalse_cases ht hf with ⟨_, hLs⟩ | ⟨c, hc, hcf, _, hLs⟩ |
      ⟨targets, cs, hteq, _, hall, hLs⟩
  · intro u₁ hu₁ u₂ hu₂ _ _ _
    rw [hLs, List.mem_singleton] at hu₁ hu₂; subst hu₁ hu₂; exact ⟨id, id⟩
  · have hc_sub : CompTreeNode.Subtree c t := by
      cases t with | node _ _ _ _ => exact .child hc (.refl _)
    rw [hLs]
    exact falseLeaves_slice_coherent (ht.subtree hc_sub) (fun w hw ↦ hL w (hw.trans hc_sub))
      (fun w hw ↦ hEA w (hw.trans hc_sub)) (hGF.subtree hc_sub) hcf
  · intro u₁ hu₁ u₂ hu₂ y hy₂ χ
    rw [hLs, List.mem_flatMap] at hu₁ hu₂
    obtain ⟨c₁, hc₁, hu₁_c₁⟩ := hu₁
    obtain ⟨c₂, hc₂, hu₂_c₂⟩ := hu₂
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
    by_cases hij : i = j
    · subst hij
      have hcmem : cs[i]'hi ∈ cs := List.getElem_mem hi
      have hc_sub : CompTreeNode.Subtree (cs[i]'hi) t := hteq ▸ .child hcmem (.refl _)
      exact falseLeaves_slice_coherent (ht.subtree hc_sub) (fun w hw ↦ hL w (hw.trans hc_sub))
        (fun w hw ↦ hEA w (hw.trans hc_sub)) (hGF.subtree hc_sub) (hall _ hcmem)
        u₁ hu₁_c₁ u₂ hu₂_c₂ y hy₂ χ
    · have ht_node : (CompTreeNode.node t.seq (.boxDB targets) false cs).IsValid := hteq ▸ ht
      have hEA_node : (CompTreeNode.node t.seq (.boxDB targets) false cs).IsEndActive := hteq ▸ hEA
      have hGF_node : (CompTreeNode.node t.seq (.boxDB targets) false cs).IsGloballyFresh :=
        hteq ▸ hGF
      obtain ⟨hGF_sib, -⟩ := (CompTreeNode.isGloballyFresh_node_iff _ _ _ _).mp hGF_node
      have hS_line : t.seq.IsLine := hL t (.refl _)
      have hc₁_sub : CompTreeNode.Subtree (cs[i]'hi) t :=
        hteq ▸ .child (List.getElem_mem hi) (.refl _)
      have hc₂_sub : CompTreeNode.Subtree (cs[j]'hj) t :=
        hteq ▸ .child (List.getElem_mem hj) (.refl _)
      have hu₁_sub := (mem_stableLeaves_props (ht.subtree hc₁_sub)
        (hall _ (List.getElem_mem hi)) u₁ hu₁_c₁).1
      have hu₂_sub := (mem_stableLeaves_props (ht.subtree hc₂_sub)
        (hall _ (List.getElem_mem hj)) u₂ hu₂_c₂).1
      refine ⟨fun ha₁ ↦ ?_, fun hcon₁ ↦ ?_⟩
      · have hyS : y ∈ t.seq.labels :=
          hGF_sib i j hi hj hij u₁ u₂ hu₁_sub hu₂_sub y (u₁.seq.mem_labels_of_mem_ant ha₁) hy₂
        have hs₁ := CompTreeNode.slice_eq_of_boxDB_subtree ht_node hS_line hEA_node
          (List.getElem_mem hi) hu₁_sub hyS
        have hs₂ := CompTreeNode.slice_eq_of_boxDB_subtree ht_node hS_line hEA_node
          (List.getElem_mem hj) hu₂_sub hyS
        exact (hs₂.2.1 χ).mpr ((hs₁.2.1 χ).mp ha₁)
      · have hyS : y ∈ t.seq.labels :=
          hGF_sib i j hi hj hij u₁ u₂ hu₁_sub hu₂_sub y (u₁.seq.mem_labels_of_mem_con hcon₁) hy₂
        have hs₁ := CompTreeNode.slice_eq_of_boxDB_subtree ht_node hS_line hEA_node
          (List.getElem_mem hi) hu₁_sub hyS
        have hs₂ := CompTreeNode.slice_eq_of_boxDB_subtree ht_node hS_line hEA_node
          (List.getElem_mem hj) hu₂_sub hyS
        exact (hs₂.2.2 χ).mpr ((hs₁.2.2 χ).mp hcon₁)
termination_by sizeOf t
decreasing_by
  · exact sizeOf_lt_of_mem_children hc
  · exact sizeOf_lt_of_boxDB_child hteq hcmem

private lemma falseLeaves_box_con_witness {Atm : Type u} {Lab : Type v} {t : CompTreeNode Atm Lab}
    (ht : t.IsValid) (hL : t.IsLineLike) (hEA : t.IsEndActive) (hf : t.val = false) :
    ∀ u₁ ∈ t.pruneFalse.stableLeaves, ∀ (y : Lab) (χ : Formula Atm),
      (y, χ.box) ∈ u₁.seq.con → (∀ w : Lab, (y, w) ∉ t.seq.rel) →
      ∃ u₂ ∈ t.pruneFalse.stableLeaves, ∃ z : Lab,
        (y, z) ∈ u₂.seq.rel ∧ (z, χ) ∈ u₂.seq.con := by
  rcases pruneFalse_cases ht hf with ⟨hStab, hLs⟩ | ⟨c, hc, hcf, hrel_eq, hLs⟩ |
      ⟨targets, cs, hteq, _, hall, hLs⟩
  · intro u₁ hu₁ y χ hcon hy_out
    rw [hLs, List.mem_singleton] at hu₁; subst hu₁
    exact False.elim (hStab.2 y χ ⟨u₁.seq.mem_labels_of_mem_con hcon, hy_out⟩ hcon)
  · intro u₁ hu₁ y χ hcon hy_out
    have hc_sub : CompTreeNode.Subtree c t := by
      cases t with | node _ _ _ _ => exact .child hc (.refl _)
    rw [hLs] at hu₁ ⊢
    exact falseLeaves_box_con_witness (ht.subtree hc_sub) (fun w hw ↦ hL w (hw.trans hc_sub))
      (fun w hw ↦ hEA w (hw.trans hc_sub)) hcf u₁ hu₁ y χ hcon (hrel_eq ▸ hy_out)
  · intro u₁ hu₁ y χ hcon hy_out
    rw [hLs, List.mem_flatMap] at hu₁
    obtain ⟨c₁, hc₁, hu₁_c₁⟩ := hu₁
    have ht_node : (CompTreeNode.node t.seq (.boxDB targets) false cs).IsValid := hteq ▸ ht
    have hEA_node : (CompTreeNode.node t.seq (.boxDB targets) false cs).IsEndActive := hteq ▸ hEA
    obtain ⟨⟨_, _, _, _, _, hComplete, heq, hidx⟩, -, -⟩ :=
      (CompTreeNode.isValid_node_iff _ _ _ _).mp ht_node
    by_cases hyS : y ∈ t.seq.labels
    · have hc₁_sub : CompTreeNode.Subtree c₁ t := hteq ▸ .child hc₁ (.refl _)
      have hu₁_sub := (mem_stableLeaves_props (ht.subtree hc₁_sub) (hall c₁ hc₁) u₁ hu₁_c₁).1
      have hs₁ := CompTreeNode.slice_eq_of_boxDB_subtree ht_node (hL t (.refl _)) hEA_node
        hc₁ hu₁_sub hyS
      have hcon_S : (y, χ.box) ∈ t.seq.con := (hs₁.2.2 χ.box).mp hcon
      obtain ⟨z, hz_mem⟩ := hComplete y χ ⟨hyS, hy_out⟩ hcon_S
      obtain ⟨k, hk, htk⟩ := List.getElem_of_mem hz_mem
      have hk_cs : k < cs.length := by rw [← List.length_map CompTreeNode.seq, heq]; exact hk
      obtain ⟨hx_k, hy_k, hck_seq⟩ := hidx k hk
      have hck_eq : (cs[k]'hk_cs).seq =
          t.seq.extendBoxDB (targets[k]'hk).1 (targets[k]'hk).2.2 hx_k hy_k
            (targets[k]'hk).2.1 := by
        have hmap : (cs[k]'hk_cs).seq =
            (cs.map CompTreeNode.seq)[k]'(by simpa using hk_cs) := by simp
        exact hmap.trans hck_seq
      obtain ⟨u₂, hu₂_ck⟩ :=
        List.exists_mem_of_ne_nil _ (cs[k]'hk_cs).pruneFalse.stableLeaves_ne_nil
      have hck_mem : cs[k]'hk_cs ∈ cs := List.getElem_mem hk_cs
      have hck_sub : CompTreeNode.Subtree (cs[k]'hk_cs) t := hteq ▸ .child hck_mem (.refl _)
      have hu₂_sub := (mem_stableLeaves_props (ht.subtree hck_sub) (hall _ hck_mem) u₂ hu₂_ck).1
      have hmono := (ht.subtree hck_sub).rel_ant_con_subset hu₂_sub
      have hyz_ck : (y, z) ∈ (cs[k]'hk_cs).seq.rel := by
        rw [hck_eq]; simp [htk]
      have hzχ_ck : (z, χ) ∈ (cs[k]'hk_cs).seq.con := by
        rw [hck_eq]; simp [htk]
      exact ⟨u₂, hLs ▸ List.mem_flatMap.mpr ⟨cs[k]'hk_cs, hck_mem, hu₂_ck⟩,
        z, hmono.1 hyz_ck, hmono.2.2.1 hzχ_ck⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
      have hi_t : i < targets.length := by rw [← heq, List.length_map]; exact hi
      obtain ⟨hx_i, hy_i, hci_seq⟩ := hidx i hi_t
      have hci_eq : (cs[i]'hi).seq =
          t.seq.extendBoxDB (targets[i]'hi_t).1 (targets[i]'hi_t).2.2 hx_i hy_i
            (targets[i]'hi_t).2.1 := by
        have hmap : (cs[i]'hi).seq = (cs.map CompTreeNode.seq)[i]'(by simpa using hi) := by simp
        exact hmap.trans hci_seq
      have hy_out_ci : ∀ w : Lab, (y, w) ∉ (cs[i]'hi).seq.rel := by
        intro w hyw
        rw [hci_eq, TreeSequent.rel_extendBoxDB] at hyw
        rcases mem_insertEdge_iff.mp hyw with heq_edge | hyw_S
        · exact hyS ((Prod.mk.inj heq_edge).1 ▸ hx_i)
        · exact hy_out w hyw_S
      have hci_mem : cs[i]'hi ∈ cs := List.getElem_mem hi
      have hci_sub : CompTreeNode.Subtree (cs[i]'hi) t := hteq ▸ .child hci_mem (.refl _)
      obtain ⟨u₂, hu₂_ci, z, hyz, hzχ⟩ := falseLeaves_box_con_witness (ht.subtree hci_sub)
        (fun w hw ↦ hL w (hw.trans hci_sub)) (fun w hw ↦ hEA w (hw.trans hci_sub))
        (hall _ hci_mem) u₁ hu₁_c₁ y χ hcon hy_out_ci
      exact ⟨u₂, hLs ▸ List.mem_flatMap.mpr ⟨cs[i]'hi, hci_mem, hu₂_ci⟩, z, hyz, hzχ⟩
termination_by sizeOf t
decreasing_by
  · exact sizeOf_lt_of_mem_children hc
  · exact sizeOf_lt_of_boxDB_child hteq hci_mem

/-- Composed tree sequent $S^* = S_1 \odot \cdots \odot S_n$ of all stable line-sequent leaves in
the pruned `false`-downward-closure subtree of $\mathcal{T}(x : \varphi)$ when
$\mathsf{prove}(\vdash x : \varphi) = \mathsf{false}$. -/
noncomputable def composedStableSequent {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    TreeSequent Atm Lab := by
  classical
  let t₀ := (computationTree x φ).tree
  have hf₀ : t₀.val = false := (val_computationTree_eq_prove x φ).trans h
  let I : Finset (CompTreeNode Atm Lab) := t₀.pruneFalse.stableLeaves.toFinset
  have hI : I.Nonempty := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ t₀.pruneFalse.stableLeaves_ne_nil
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  have hroot : ∀ u ∈ I, u.seq.root = x := by
    intro u hu
    have hus := (mem_stableLeaves_props (computationTree x φ).valid hf₀ u
      (List.mem_toFinset.mp hu)).1
    rw [(computationTree x φ).valid.root_eq hus, seq_computationTree,
      TreeSequent.root_initSequent]
  have hwalks := falseLeavesUnionRel_rooted_walks (computationTree x φ).valid
    (computationTree_isGloballyFresh x φ) hf₀
  rw [seq_computationTree, TreeSequent.root_initSequent] at hwalks
  have hTree : IsRelTree (TreeSequent.biUnionRel I fun u ↦ u.seq.rel) := by
    intro hne
    obtain ⟨⟨_, b⟩, hab⟩ := hne
    obtain ⟨p, hp, _⟩ := hwalks b (snd_mem_relLabels hab)
    have hx_rel : x ∈ relLabels (TreeSequent.biUnionRel I fun u ↦ u.seq.rel) := by
      cases hp with
      | nil => exact snd_mem_relLabels hab
      | cons he _ => exact fst_mem_relLabels he
    exact ⟨x, hx_rel, hwalks⟩
  exact TreeSequent.mkOfSharedRootPaths I hI (fun u ↦ u.seq) x hroot hTree

/-- Relational atom membership in `composedStableSequent`. -/
@[simp] theorem mem_rel_composedStableSequent_iff {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {x : Lab} {φ : Formula Atm} {h : prove (TreeSequent.initSequent x φ) = false}
    {e : Lab × Lab} :
    e ∈ (composedStableSequent x φ h).rel ↔
      ∃ u ∈ (computationTree x φ).tree.pruneFalse.stableLeaves, e ∈ u.seq.rel := by
  classical
  change e ∈ TreeSequent.biUnionRel _ _ ↔ _
  simp

/-- Antecedent formula membership in `composedStableSequent`. -/
@[simp] theorem mem_ant_composedStableSequent_iff {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {x : Lab} {φ : Formula Atm} {h : prove (TreeSequent.initSequent x φ) = false}
    {p : Lab × Formula Atm} :
    p ∈ (composedStableSequent x φ h).ant ↔
      ∃ u ∈ (computationTree x φ).tree.pruneFalse.stableLeaves, p ∈ u.seq.ant := by
  classical
  change p ∈ TreeSequent.biUnionForm _ _ ↔ _
  simp

/-- Consequent formula membership in `composedStableSequent`. -/
@[simp] theorem mem_con_composedStableSequent_iff {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {x : Lab} {φ : Formula Atm} {h : prove (TreeSequent.initSequent x φ) = false}
    {p : Lab × Formula Atm} :
    p ∈ (composedStableSequent x φ h).con ↔
      ∃ u ∈ (computationTree x φ).tree.pruneFalse.stableLeaves, p ∈ u.seq.con := by
  classical
  change p ∈ TreeSequent.biUnionForm _ _ ↔ _
  simp

/-- The input labeled formula $(x, \varphi)$ belongs to the consequent of
`composedStableSequent x φ h`. -/
theorem init_mem_con_composedStableSequent {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    (x, φ) ∈ (composedStableSequent x φ h).con := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _
    (computationTree x φ).tree.pruneFalse.stableLeaves_ne_nil
  have hf₀ : (computationTree x φ).tree.val = false := (val_computationTree_eq_prove x φ).trans h
  have hus := (mem_stableLeaves_props (computationTree x φ).valid hf₀ u hu).1
  have hcon := ((computationTree x φ).valid.rel_ant_con_subset hus).2.2.1
  rw [seq_computationTree, TreeSequent.con_initSequent] at hcon
  exact mem_con_composedStableSequent_iff.mpr ⟨u, hu, hcon (Finset.mem_singleton_self _)⟩

/-- The root label $x$ occurs in `(composedStableSequent x φ h).labels`. -/
theorem root_mem_labels_composedStableSequent {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    x ∈ (composedStableSequent x φ h).labels :=
  (composedStableSequent x φ h).mem_labels_of_mem_con (init_mem_con_composedStableSequent x φ h)

/-- The root of `composedStableSequent x φ h` equals $x$. -/
@[simp] theorem root_composedStableSequent {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    (composedStableSequent x φ h).root = x := by
  symm
  rw [← TreeSequent.eq_root_iff_forall_existsUnique_walk]
  refine ⟨root_mem_labels_composedStableSequent x φ h, fun y hy ↦ ?_⟩
  by_cases hne : (composedStableSequent x φ h).rel.Nonempty
  · rw [TreeSequent.labels_eq_relLabels_of_nonempty hne] at hy
    have hf₀ : (computationTree x φ).tree.val = false :=
      (val_computationTree_eq_prove x φ).trans h
    have hwalks := falseLeavesUnionRel_rooted_walks (computationTree x φ).valid
      (computationTree_isGloballyFresh x φ) hf₀
    rw [seq_computationTree, TreeSequent.root_initSequent] at hwalks
    have hrel_eq : (composedStableSequent x φ h).rel =
        falseLeavesUnionRel (computationTree x φ).tree := by
      ext e; simp [mem_falseLeavesUnionRel_iff]
    rw [hrel_eq] at hy ⊢
    exact hwalks y hy
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hne
    have hy_eq : y = x := by
      rw [TreeSequent.labels_eq_seqFormLabels_of_empty hemp] at hy
      have hf₀ : (computationTree x φ).tree.val = false :=
        (val_computationTree_eq_prove x φ).trans h
      rcases mem_seqFormLabels_iff.mp hy with ha | hc
      · obtain ⟨χ, hmem⟩ := mem_formLabels_iff.mp ha
        obtain ⟨u, hu, hmem_u⟩ := mem_ant_composedStableSequent_iff.mp hmem
        have hemp_u : u.seq.rel = ∅ := Finset.subset_empty.mp (hemp ▸ fun e he ↦
          mem_rel_composedStableSequent_iff.mpr ⟨u, hu, he⟩)
        have hyl : y ∈ u.seq.labels := u.seq.mem_labels_of_mem_ant hmem_u
        have hus := (mem_stableLeaves_props (computationTree x φ).valid hf₀ u hu).1
        rw [u.seq.labels_eq_singleton_root_of_empty hemp_u,
          (computationTree x φ).valid.root_eq hus, seq_computationTree,
          TreeSequent.root_initSequent, Finset.mem_singleton] at hyl
        exact hyl
      · obtain ⟨χ, hmem⟩ := mem_formLabels_iff.mp hc
        obtain ⟨u, hu, hmem_u⟩ := mem_con_composedStableSequent_iff.mp hmem
        have hemp_u : u.seq.rel = ∅ := Finset.subset_empty.mp (hemp ▸ fun e he ↦
          mem_rel_composedStableSequent_iff.mpr ⟨u, hu, he⟩)
        have hyl : y ∈ u.seq.labels := u.seq.mem_labels_of_mem_con hmem_u
        have hus := (mem_stableLeaves_props (computationTree x φ).valid hf₀ u hu).1
        rw [u.seq.labels_eq_singleton_root_of_empty hemp_u,
          (computationTree x φ).valid.root_eq hus, seq_computationTree,
          TreeSequent.root_initSequent, Finset.mem_singleton] at hyl
        exact hyl
    subst hy_eq
    refine ⟨[y], .nil y, fun p hp ↦ ?_⟩
    cases hp with | nil => rfl | cons he _ => simp [hemp] at he

/-- Acyclicity of `(composedStableSequent x φ h).rel` restricted to its label subtype. -/
theorem composedStableSequent_rel_acyclic {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false)
    (w : { w : Lab // w ∈ (composedStableSequent x φ h).labels }) :
    ¬ Relation.TransGen (fun a b : { w : Lab // w ∈ (composedStableSequent x φ h).labels } ↦
        (a.1, b.1) ∈ (composedStableSequent x φ h).rel) w w := by
  intro hww
  have hto : ∀ {a b : { w : Lab // w ∈ (composedStableSequent x φ h).labels }},
      Relation.TransGen (fun u v ↦ (u.1, v.1) ∈ (composedStableSequent x φ h).rel) a b →
      Relation.TransGen (fun u v : Lab ↦ (u, v) ∈ (composedStableSequent x φ h).rel) a.1 b.1 := by
    intro a b hab
    induction hab with
    | single he => exact .single he
    | tail _ he ih => exact ih.tail he
  exact (composedStableSequent x φ h).isRelTree_rel.transGen_irrefl w.1 (hto hww)

/-- Finite relational $\mathsf{GL}$-model $\mathcal{M} = (\mathcal{W}, \mathcal{R}, \mathcal{V})$
extracted from the composed stable sequent $S^* = \mathsf{composedStableSequent}\ x\ \varphi\ h$,
with world carrier $\mathcal{W} = \mathsf{Lab}(S^*)$, transitive-closure accessibility along
$S^*.\mathsf{rel}$, and atomic valuation $y \in \mathcal{V}(p) \iff y : p \in S^*.\mathsf{ant}$. -/
@[expose] noncomputable def extractedCounterModel {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    GLModel.{u, v} Atm :=
  @GLModel.ofTransClosure Atm { w : Lab // w ∈ (composedStableSequent x φ h).labels }
    ⟨⟨x, root_mem_labels_composedStableSequent x φ h⟩⟩
    (Finite.of_fintype { w : Lab // w ∈ (composedStableSequent x φ h).labels })
    (fun a b ↦ (a.1, b.1) ∈ (composedStableSequent x φ h).rel)
    (composedStableSequent_rel_acyclic x φ h)
    (fun p ↦ { w | (w.1, .var p) ∈ (composedStableSequent x φ h).ant })

/-- World carrier of `extractedCounterModel`. -/
@[simp] theorem world_extractedCounterModel {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    (extractedCounterModel x φ h).World =
      { w : Lab // w ∈ (composedStableSequent x φ h).labels } := rfl

/-- Accessibility in `extractedCounterModel` coincides with `Relation.TransGen` over
`(composedStableSequent x φ h).rel`. -/
theorem mem_rel_extractedCounterModel_iff {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {x : Lab} {φ : Formula Atm} {h : prove (TreeSequent.initSequent x φ) = false}
    {u v : (extractedCounterModel x φ h).World} :
    (u, v) ∈ (extractedCounterModel x φ h).rel ↔
      Relation.TransGen (fun a b : Lab ↦ (a, b) ∈ (composedStableSequent x φ h).rel) u.1 v.1 := by
  change Relation.TransGen _ u v ↔ _
  refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
  · induction hab with
    | single he => exact .single he
    | tail _ he ih => exact ih.tail he
  · generalize ha : u.1 = a, hb : v.1 = b at hab
    induction hab generalizing u v with
    | single he =>
        subst ha hb
        exact .single he
    | @tail c d _ h_cd ih =>
        subst ha hb
        let cW : (extractedCounterModel x φ h).World :=
          ⟨c, (composedStableSequent x φ h).fst_mem_labels_of_mem_rel h_cd⟩
        exact (ih (u := u) (v := cW) rfl rfl).tail h_cd

/-- Atomic valuation in `extractedCounterModel`. -/
@[simp] theorem mem_val_extractedCounterModel_iff {Atm : Type u} {Lab : Type v} [Infinite Lab]
    {x : Lab} {φ : Formula Atm} {h : prove (TreeSequent.initSequent x φ) = false}
    {p : Atm} {w : (extractedCounterModel x φ h).World} :
    w ∈ (extractedCounterModel x φ h).val p ↔
      (w.1, .var p) ∈ (composedStableSequent x φ h).ant := Iff.rfl

private lemma transGen_to_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) : Relation.ReflTransGen R a b := by
  induction h with
  | single he => exact Relation.ReflTransGen.tail .refl he
  | tail _ he ih => exact ih.tail he

private lemma extractedCounterModel_truth_refutation_aux {Atm : Type u} {Lab : Type v}
    [Infinite Lab] (x : Lab) (φ : Formula Atm)
    (h : prove (TreeSequent.initSequent x φ) = false) :
    ∀ (n : ℕ) (χ : Formula Atm), χ.symbolLength ≤ n →
      ∀ (y : Lab) (hy : y ∈ (composedStableSequent x φ h).labels),
        ((y, χ) ∈ (composedStableSequent x φ h).ant →
          (extractedCounterModel x φ h).Satisfies ⟨y, hy⟩ χ) ∧
        ((y, χ) ∈ (composedStableSequent x φ h).con →
          ¬ (extractedCounterModel x φ h).Satisfies ⟨y, hy⟩ χ) := by
  let S_star := composedStableSequent x φ h
  let M := extractedCounterModel x φ h
  have hf₀ : (computationTree x φ).tree.val = false := (val_computationTree_eq_prove x φ).trans h
  have hprops := mem_stableLeaves_props (computationTree x φ).valid hf₀
  have hslice := falseLeaves_slice_coherent (computationTree x φ).valid
    (computationTree_isLineLike x φ) (computationTree_isEndActive x φ)
    (computationTree_isGloballyFresh x φ) hf₀
  have hbox_wit := falseLeaves_box_con_witness (computationTree x φ).valid
    (computationTree_isLineLike x φ) (computationTree_isEndActive x φ) hf₀
  intro n
  induction n with
  | zero =>
      intro χ hlen
      exact False.elim (Nat.not_le_of_gt χ.symbolLength_pos hlen)
  | succ n ih =>
      intro χ hlen y hy
      cases χ with
      | var p =>
          refine ⟨fun ha ↦ ha, fun hc hsat ↦ ?_⟩
          have ha : (y, .var p) ∈ S_star.ant := hsat
          obtain ⟨u₁, hu₁, ha₁⟩ := mem_ant_composedStableSequent_iff.mp ha
          obtain ⟨u₂, hu₂, hc₂⟩ := mem_con_composedStableSequent_iff.mp hc
          have ha₂ := (hslice u₁ hu₁ u₂ hu₂ y (u₂.seq.mem_labels_of_mem_con hc₂) (.var p)).1 ha₁
          exact (hprops u₂ hu₂).2.1.1 y p ha₂ hc₂
      | bot =>
          refine ⟨fun ha ↦ ?_, fun _ ↦ M.not_satisfies_bot ⟨y, hy⟩⟩
          obtain ⟨u₁, hu₁, ha₁⟩ := mem_ant_composedStableSequent_iff.mp ha
          exact False.elim ((hprops u₁ hu₁).2.1.2.2.1 y ha₁)
      | imp ψ₁ ψ₂ =>
          simp at hlen
          have ih₁ := ih ψ₁ (by omega) y hy
          have ih₂ := ih ψ₂ (by omega) y hy
          refine ⟨fun ha hψ₁ ↦ ?_, fun hc himp ↦ ?_⟩
          · obtain ⟨u₁, hu₁, ha₁⟩ := mem_ant_composedStableSequent_iff.mp ha
            rcases (hprops u₁ hu₁).2.1.2.2.2.1 y ψ₁ ψ₂ ha₁ with ha_ψ₂ | hc_ψ₁
            · exact ih₂.1 (mem_ant_composedStableSequent_iff.mpr ⟨u₁, hu₁, ha_ψ₂⟩)
            · exact False.elim
                (ih₁.2 (mem_con_composedStableSequent_iff.mpr ⟨u₁, hu₁, hc_ψ₁⟩) hψ₁)
          · obtain ⟨u₁, hu₁, hc₁⟩ := mem_con_composedStableSequent_iff.mp hc
            obtain ⟨ha_ψ₁, hc_ψ₂⟩ := (hprops u₁ hu₁).2.1.2.2.2.2.1 y ψ₁ ψ₂ hc₁
            exact ih₂.2 (mem_con_composedStableSequent_iff.mpr ⟨u₁, hu₁, hc_ψ₂⟩)
              (himp (ih₁.1 (mem_ant_composedStableSequent_iff.mpr ⟨u₁, hu₁, ha_ψ₁⟩)))
      | box ψ =>
          simp at hlen
          refine ⟨fun ha zW hyzW ↦ ?_, fun hc hbox ↦ ?_⟩
          · have hyz : Relation.TransGen (fun a b ↦ (a, b) ∈ S_star.rel) y zW.1 :=
              mem_rel_extractedCounterModel_iff.mp hyzW
            have hlast : ∃ w₀, (w₀, zW.1) ∈ S_star.rel := by
              cases hyz with | single e => exact ⟨y, e⟩ | tail _ e => exact ⟨_, e⟩
            obtain ⟨w₀, hw₀z⟩ := hlast
            have hSne : S_star.rel.Nonempty := ⟨(w₀, zW.1), hw₀z⟩
            obtain ⟨u₂, hu₂, hw₀z_u₂⟩ := mem_rel_composedStableSequent_iff.mp hw₀z
            have hz_u₂ : zW.1 ∈ u₂.seq.labels := u₂.seq.snd_mem_labels_of_mem_rel hw₀z_u₂
            obtain ⟨pz, hpz, _⟩ := u₂.seq.existsUnique_walk_from_root hz_u₂
            have hu₂_root : u₂.seq.root = S_star.isRelTree_rel.root hSne := by
              rw [← S_star.root_eq_of_nonempty hSne, root_composedStableSequent,
                (computationTree x φ).valid.root_eq (hprops u₂ hu₂).1,
                seq_computationTree, TreeSequent.root_initSequent]
            have hsub_u₂ : u₂.seq.rel ⊆ S_star.rel :=
              fun _ he ↦ mem_rel_composedStableSequent_iff.mpr ⟨u₂, hu₂, he⟩
            have hpz' : IsRelWalk u₂.seq.rel (S_star.isRelTree_rel.root hSne) zW.1 pz :=
              hu₂_root ▸ hpz
            have hyz_u₂ : Relation.TransGen (fun a b ↦ (a, b) ∈ u₂.seq.rel) y zW.1 :=
              S_star.isRelTree_rel.transGen_sub_of_walk_from_root hSne hsub_u₂ hpz' hyz
            have hy_u₂ : y ∈ u₂.seq.labels := by
              obtain ⟨q, hq, hqlen⟩ := IsRelWalk.exists_ge_two_iff_transGen.mpr hyz_u₂
              exact TreeSequent.mem_labels_iff.mpr (Or.inl
                (hq.mem_relLabels_of_mem hqlen (hq.head_eq ▸ List.head_mem hq.ne_nil)))
            obtain ⟨u₁, hu₁, ha₁⟩ := mem_ant_composedStableSequent_iff.mp ha
            have ha₂_box : (y, ψ.box) ∈ u₂.seq.ant :=
              (hslice u₁ hu₁ u₂ hu₂ y hy_u₂ ψ.box).1 ha₁
            have hz_ψ : (zW.1, ψ) ∈ u₂.seq.ant := by
              cases hyz_u₂ with
              | single eyz =>
                  exact ((hprops u₂ hu₂).2.1.2.2.2.2.2 y zW.1 ψ eyz ha₂_box).2
              | @tail w₁ _ h_yw₁ ew₁z =>
                  have hw₁_box := (hprops u₂ hu₂).2.1.box_reflTransGen
                    (transGen_to_reflTransGen h_yw₁) ha₂_box
                  exact ((hprops u₂ hu₂).2.1.2.2.2.2.2 w₁ zW.1 ψ ew₁z hw₁_box).2
            exact (ih ψ (by omega) zW.1 zW.2).1
              (mem_ant_composedStableSequent_iff.mpr ⟨u₂, hu₂, hz_ψ⟩)
          · obtain ⟨u₁, hu₁, hc₁⟩ := mem_con_composedStableSequent_iff.mp hc
            have hy_out₀ : ∀ w : Lab, (y, w) ∉ (computationTree x φ).tree.seq.rel := by
              intro w; rw [seq_computationTree, TreeSequent.rel_initSequent]; simp
            obtain ⟨u₂, hu₂, z, hyz_u₂, hzχ_u₂⟩ := hbox_wit u₁ hu₁ y ψ hc₁ hy_out₀
            have hyz_S : (y, z) ∈ S_star.rel :=
              mem_rel_composedStableSequent_iff.mpr ⟨u₂, hu₂, hyz_u₂⟩
            have hz_S : z ∈ S_star.labels := S_star.snd_mem_labels_of_mem_rel hyz_S
            have hz_con : (z, ψ) ∈ S_star.con :=
              mem_con_composedStableSequent_iff.mpr ⟨u₂, hu₂, hzχ_u₂⟩
            have hyz_M : ((⟨y, hy⟩ : M.World), (⟨z, hz_S⟩ : M.World)) ∈ M.rel :=
              mem_rel_extractedCounterModel_iff.mpr (.single hyz_S)
            exact (ih ψ (by omega) z hz_S).2 hz_con (hbox ⟨z, hz_S⟩ hyz_M)

/-- Mutual Truth and Refutation Lemma on the composed stable sequent $S^*$ and extracted model
$\mathcal{M}$: for every $y \in \mathsf{Lab}(S^*)$, formulas in $S^*.\mathsf{ant}$ at $y$ hold at
$y$ in $\mathcal{M}$ while formulas in $S^*.\mathsf{con}$ at $y$ fail at $y$ in $\mathcal{M}$. -/
theorem extractedCounterModel_truth_refutation {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false)
    {y : Lab} (hy : y ∈ (composedStableSequent x φ h).labels) (χ : Formula Atm) :
    ((y, χ) ∈ (composedStableSequent x φ h).ant →
      (extractedCounterModel x φ h).Satisfies ⟨y, hy⟩ χ) ∧
    ((y, χ) ∈ (composedStableSequent x φ h).con →
      ¬ (extractedCounterModel x φ h).Satisfies ⟨y, hy⟩ χ) :=
  extractedCounterModel_truth_refutation_aux x φ h χ.symbolLength χ le_rfl y hy

/-- The root world $x$ of `extractedCounterModel x φ h` refutes $\varphi$. -/
theorem not_satisfies_extractedCounterModel_root {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    ¬ (extractedCounterModel x φ h).Satisfies
      ⟨x, root_mem_labels_composedStableSequent x φ h⟩ φ :=
  (extractedCounterModel_truth_refutation x φ h
    (root_mem_labels_composedStableSequent x φ h) φ).2
    (init_mem_con_composedStableSequent x φ h)

/-- The finite relational model `extractedCounterModel x φ h` extracted from the computation tree
of a failed proof-search run refutes $\varphi$ ($\mathcal{M} \not\models \varphi$). -/
theorem not_models_extractedCounterModel {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    ¬ (extractedCounterModel x φ h).Models φ :=
  fun hM ↦ not_satisfies_extractedCounterModel_root x φ h
    (hM ⟨x, root_mem_labels_composedStableSequent x φ h⟩)

/-- If $\mathsf{prove}(\vdash x : \varphi) = \mathsf{false}$, a composed tree sequent $S^*$ and a
finite $\mathsf{GL}$-model $\mathcal{M}$ on world set $\mathsf{Lab}(S^*)$ can be extracted from
$\mathcal{T}(x : \varphi)$ such that $\mathcal{M} \not\models \varphi$. -/
theorem exists_countermodel_of_prove_eq_false {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    ∃ (S_star : TreeSequent Atm Lab) (M : GLModel.{u, v} Atm),
      S_star.root = x ∧ M.World = { w : Lab // w ∈ S_star.labels } ∧ ¬ M.Models φ :=
  ⟨composedStableSequent x φ h, extractedCounterModel x φ h,
    root_composedStableSequent x φ h, rfl, not_models_extractedCounterModel x φ h⟩

/-- Small-universe counter-model existence: if $\mathsf{prove}(\vdash x : \varphi) =
\mathsf{false}$, there exists a finite `GLModel.{u, 0} Atm` refuting $\varphi$. -/
theorem exists_glModel_zero_not_models_of_prove_eq_false {Atm : Type u} {Lab : Type v}
    [Infinite Lab] (x : Lab) (φ : Formula Atm)
    (h : prove (TreeSequent.initSequent x φ) = false) :
    ∃ M₀ : GLModel.{u, 0} Atm, ¬ M₀.Models φ := by
  let M := extractedCounterModel x φ h
  have : Finite M.World :=
    Finite.of_fintype { w : Lab // w ∈ (composedStableSequent x φ h).labels }
  exact M.exists_glModel_zero_not_models_of_finite (not_models_extractedCounterModel x φ h)

/-- If $\mathsf{prove}(\vdash x : \varphi) = \mathsf{false}$, then $\varphi$ is not valid in
$\mathsf{GL}$. -/
theorem not_isValid_of_prove_eq_false {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) (h : prove (TreeSequent.initSequent x φ) = false) :
    ¬ φ.IsValid := by
  obtain ⟨M₀, hM₀⟩ := exists_glModel_zero_not_models_of_prove_eq_false x φ h
  exact fun hv ↦ hM₀ (hv M₀)

end CounterModelExtraction

section DecisionBiconditionals

/-- Universe-polymorphic syntactic decision biconditional: `prove (⊢ x : φ) = true` iff $\varphi$
is valid across all `GLModel`s in `Type w`. -/
theorem prove_initSequent_eq_true_iff_isValidUniv {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    prove (TreeSequent.initSequent x φ) = true ↔ Formula.IsValidUniv.{u, w} φ := by
  refine ⟨isValidUniv_of_prove_eq_true x φ, fun hval ↦ ?_⟩
  by_contra hne
  have hfalse : prove (TreeSequent.initSequent x φ) = false := Bool.eq_false_iff.mpr hne
  exact not_isValid_of_prove_eq_false x φ hfalse hval.isValid

/-- Syntactic decision biconditional for success: `prove (⊢ x : φ) = true` iff $\varphi$ is
valid. -/
theorem prove_initSequent_eq_true_iff_isValid {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    prove (TreeSequent.initSequent x φ) = true ↔ φ.IsValid :=
  prove_initSequent_eq_true_iff_isValidUniv.{u, v, 0} x φ

/-- Syntactic decision biconditional for failure: `prove (⊢ x : φ) = false` iff $\varphi$ is not
valid. -/
theorem prove_initSequent_eq_false_iff_not_isValid {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    prove (TreeSequent.initSequent x φ) = false ↔ ¬ φ.IsValid := by
  rw [← Bool.not_eq_true, prove_initSequent_eq_true_iff_isValid]

/-- Soundness and completeness of $\mathsf{CSGL}$ on initial formula sequents: $\varphi$ is valid
in $\mathsf{GL}$ if and only if $\vdash x : \varphi$ admits a $\mathsf{CSGL}$ proof. -/
theorem isValid_iff_nonempty_csglProof_initSequent {Atm : Type u} {Lab : Type v} [Infinite Lab]
    (x : Lab) (φ : Formula Atm) :
    φ.IsValid ↔ Nonempty (CSGLProof (TreeSequent.initSequent x φ)) := by
  refine ⟨fun hv ↦ ?_, fun ⟨d⟩ ↦ (TreeSequent.isValid_initSequent_iff x φ).mp d.isValid⟩
  obtain ⟨d, -, -⟩ := exists_lineLike_endActive_proof_of_prove_eq_true x φ
    ((prove_initSequent_eq_true_iff_isValid x φ).mpr hv)
  exact ⟨d⟩

/-- Line-like and end-active completeness of $\mathsf{CSGL}$ on initial formula sequents:
$\varphi$ is valid in $\mathsf{GL}$ iff $\vdash x : \varphi$ admits a line-like, end-active
$\mathsf{CSGL}$ proof. -/
theorem isValid_iff_exists_lineLike_endActive_csglProof {Atm : Type u} {Lab : Type v}
    [Infinite Lab] (x : Lab) (φ : Formula Atm) :
    φ.IsValid ↔
      ∃ d : CSGLProof (TreeSequent.initSequent x φ), d.IsLineLike ∧ d.IsEndActive :=
  ⟨fun hv ↦ exists_lineLike_endActive_proof_of_prove_eq_true x φ
      ((prove_initSequent_eq_true_iff_isValid x φ).mpr hv),
    fun ⟨d, _, _⟩ ↦ (TreeSequent.isValid_initSequent_iff x φ).mp d.isValid⟩

end DecisionBiconditionals

end Papers.arxiv_2606_03484
