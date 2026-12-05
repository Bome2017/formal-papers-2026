module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.Defs

/-!
# Non-Degenerate Joint Witnesses for `𝔾`-Neural Networks and Partial-Domain Networks

Provides unconditional, non-degenerate joint-hypothesis witnesses inhabiting
`DefinableGateDictionary S 𝔾 ∧ IsGNeuralNetwork 𝔾 f` (Proposition 2.8 / Assumption 2.9,
`00___arxiv.tex:496-506`) and `DefinablePartialGateDictionary S 𝔾 ∧ IsPartialGNeuralNetwork 𝔾 dom f`
on a proper nonempty definable domain `dom ⊂ ℝ^{2 + 6}` (Appendix B.1 partial-domain remark,
`00___arxiv.tex:1406-1408`) for every o-minimal structure `S` expanding the real field.

## Main declarations

- `exists_nondegenerate_definable_isGNeuralNetwork`
- `exists_nondegenerate_definable_isPartialGNeuralNetwork`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Real (OMinimalStructure)

private def witnessDag : Digraph (Fin 3) := ⟨fun u v ↦ u.1 < 2 ∧ v = Fin.last 2⟩

private lemma witnessDag_isSource (v : Fin 3) : witnessDag.IsSource v ↔ v.1 < 2 :=
  Digraph.isSource_iff.trans
    ⟨fun hs ↦ by_contra fun hge ↦ hs ⟨0, by omega⟩
      ⟨Nat.zero_lt_two, Fin.ext (by have := v.2; simp [Fin.last]; omega)⟩,
     fun hv _ ⟨_, huv⟩ ↦ by subst huv; exact lt_irrefl 2 hv⟩

private lemma witnessDag_isSink (v : Fin 3) : witnessDag.IsSink v ↔ v = Fin.last 2 :=
  Digraph.isSink_iff.trans
    ⟨fun hs ↦ by_contra fun hne ↦ hs (Fin.last 2)
      ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v.2) (fun heq ↦ hne (Fin.ext heq)), rfl⟩,
     fun hv _ ⟨hvw, _⟩ ↦ by subst hv; exact lt_irrefl 2 hvw⟩

private lemma witnessDag_parentFinset_last :
    dagParentFinset witnessDag (Fin.last 2) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective 2⟩ := by
  ext u
  simp only [mem_dagParentFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  change (u.1 < 2 ∧ Fin.last 2 = Fin.last 2) ↔ ∃ a : Fin 2, a.castSucc = u
  exact ⟨fun ⟨hu, _⟩ ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ ⟨by subst hi; exact i.2, rfl⟩⟩

private lemma witnessDag_outputFinset : dagOutputFinset witnessDag = {Fin.last 2} := by
  ext v; simp [witnessDag_isSink]

private lemma witnessDag_compFinset : dagCompFinset witnessDag = {Fin.last 2} := by
  ext v; rw [mem_dagCompFinset_iff, Finset.mem_singleton, witnessDag_isSource]
  exact ⟨fun hv ↦ Fin.ext (by have := v.2; simp [Fin.last]; omega), fun hv ↦ by subst hv; simp⟩

private abbrev witnessAddPartialGate (dom : Set (Fin (2 + 2) → ℝ)) : PartialParametricGate where
  inDim := 2
  paramDim := 2
  outDim := 2
  inDim_pos := by omega
  paramDim_pos := by omega
  outDim_pos := by omega
  dom := dom
  eval u p i := u i + p i

private abbrev witnessAddPartialNet (dom : Set (Fin (2 + 2) → ℝ)) :
    PartialGNeuralNetwork {witnessAddPartialGate dom} 2 6 2 where
  numNodes := 3
  numNodes_pos := by omega
  dag := witnessDag
  adj_lt := fun _ _ ⟨hu, hv⟩ ↦ by subst hv; exact Fin.lt_def.mpr hu
  liftMatrix := fun v _ j ↦ if v.1 = j.1 then 1 else 0
  liftMatrix_binary := fun _ _ _ ↦ by split_ifs <;> [exact .inr rfl; exact .inl rfl]
  gate := fun _ _ ↦ witnessAddPartialGate dom
  gate_mem := fun _ _ ↦ Set.mem_singleton _
  gate_inDim := fun v hv ↦ by
    have hv2 : v = Fin.last 2 := Fin.ext (by
      have := mt (witnessDag_isSource v).mpr hv; have := v.2; simp [Fin.last]; omega)
    subst hv2; rw [witnessDag_parentFinset_last, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        dagNodeDim witnessDag (fun _ _ ↦ (witnessAddPartialGate dom).outDim) (Fin.castSucc i) = 1 :=
      fun i _ ↦ dagNodeDim_of_isSource ((witnessDag_isSource (Fin.castSucc i)).mpr i.2)
    rw [Finset.sum_congr rfl h1]; rfl
  paramDim_eq := by
    rw [witnessDag_outputFinset, Finset.sum_singleton,
      dagNodeDim_of_not_isSource (by rw [witnessDag_isSource]; simp), Finset.sum_const,
      Finset.card_attach, witnessDag_compFinset, Finset.card_singleton, one_smul]
    rfl

private lemma witnessAddPartialNet_parentState_const (dom : Set (Fin (2 + 2) → ℝ))
    (c : ℝ) (θ : Fin 6 → ℝ) (k : Fin ((witnessAddPartialNet dom).parentDim (Fin.last 2))) :
    (witnessAddPartialNet dom).parentState (fun _ ↦ c) θ (Fin.last 2) k = c := by
  let pnet := witnessAddPartialNet dom
  rw [PartialGNeuralNetwork.parentState_def]
  obtain ⟨⟨⟨u, hu⟩, m⟩, hm⟩ := (finsetBlockEquiv (dagParentFinset witnessDag (Fin.last 2))
    (fun w ↦ pnet.stateDim w)).surjective k
  rw [← hm, finsetBlockConcat_apply_equiv]
  have hu_src : witnessDag.IsSource u :=
    (witnessDag_isSource u).mpr (mem_dagParentFinset_iff.mp hu).1
  rw [PartialGNeuralNetwork.nodeState_of_isSource _ _ _ hu_src]
  have hu2 : u.1 < 2 := (witnessDag_isSource u).mp hu_src
  change ∑ j : Fin 2, (if u.1 = j.1 then (1 : ℝ) else 0) * c = c
  fin_cases u <;> simp [Fin.sum_univ_two] at hu2 ⊢

private lemma witnessAddPartialNet_eval_const (dom : Set (Fin (2 + 2) → ℝ)) (c b : ℝ) :
    (witnessAddPartialNet dom).eval (fun _ ↦ c)
      ((witnessAddPartialNet dom).packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) 0 = 2 * (c + b) := by
  let pnet := witnessAddPartialNet dom
  have h2 : ¬ witnessDag.IsSource (Fin.last 2) := by rw [witnessDag_isSource]; simp
  have hconst : ∀ k : Fin pnet.outStateDim, pnet.outputState (fun _ ↦ c)
      (pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) k = c + b := fun k ↦ by
    rw [PartialGNeuralNetwork.outputState_def]
    obtain ⟨⟨⟨v, hv⟩, j⟩, hk⟩ :=
      (finsetBlockEquiv (dagOutputFinset witnessDag) (fun u ↦ pnet.stateDim u)).surjective k
    rw [← hk, finsetBlockConcat_apply_equiv]
    have hv2 : v = Fin.last 2 := Finset.mem_singleton.mp (witnessDag_outputFinset ▸ hv)
    have hns : ∀ (w : Fin 3) (hw : w = Fin.last 2) (m : Fin (pnet.stateDim w)),
        pnet.nodeState (fun _ ↦ c) (pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) w m = c + b := by
      intro w hw m; subst hw; rw [PartialGNeuralNetwork.nodeState_of_not_isSource _ _ _ h2]
      change pnet.parentState (fun _ ↦ c) _ (Fin.last 2) _ +
        pnet.gateParam (pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) (Fin.last 2) h2 _ = c + b
      rw [witnessAddPartialNet_parentState_const, PartialGNeuralNetwork.gateParam_packParams]
    exact hns v hv2 j
  have hdim : pnet.outStateDim = 2 := by
    rw [PartialGNeuralNetwork.outStateDim_def, show pnet.dag = witnessDag from rfl,
      witnessDag_outputFinset, Finset.sum_singleton,
      PartialGNeuralNetwork.stateDim_of_not_isSource _ h2]
  rw [PartialGNeuralNetwork.eval_apply]
  have hterm : ∀ k : Fin pnet.outStateDim, pnet.readoutMatrix
      (pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) 0 k * pnet.outputState (fun _ ↦ c)
        (pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) k = c + b := fun k ↦ by
    rw [PartialGNeuralNetwork.readoutMatrix_packParams, one_mul, hconst]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hdim, nsmul_eq_mul, Nat.cast_ofNat]

/-- Unconditional non-degenerate joint-hypothesis witness for `DefinableGateDictionary S 𝔾 ∧
IsGNeuralNetwork 𝔾 f` with `d_in = 2`, `d_out = 2`, `P = 6`, separating both inputs and
parameters in every o-minimal structure `S` expanding the real field. -/
theorem exists_nondegenerate_definable_isGNeuralNetwork (S : OMinimalStructure) :
    ∃ (𝔾 : GateDictionary) (f : (Fin 2 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ)),
      DefinableGateDictionary S 𝔾 ∧ IsGNeuralNetwork 𝔾 f ∧
      (∃ x₁ x₂ θ, f x₁ θ ≠ f x₂ θ) ∧ (∃ x θ₁ θ₂, f x θ₁ ≠ f x θ₂) := by
  let g : ParametricGate :=
    { inDim := 2, paramDim := 2, outDim := 2, inDim_pos := by omega, paramDim_pos := by omega,
      outDim_pos := by omega, eval := fun u p i ↦ u i + p i }
  let pnet := witnessAddPartialNet Set.univ
  let net : GNeuralNetwork {g} 2 6 2 :=
    { numNodes := 3, numNodes_pos := by omega, dag := witnessDag, adj_lt := pnet.adj_lt,
      liftMatrix := pnet.liftMatrix, liftMatrix_binary := pnet.liftMatrix_binary,
      gate := fun _ _ ↦ g, gate_mem := fun _ _ ↦ Set.mem_singleton g,
      gate_inDim := pnet.gate_inDim, paramDim_eq := pnet.paramDim_eq }
  have h𝔾 : DefinableGateDictionary S {g} := definableGateDictionary_iff.mpr fun h hh ↦ by
    rw [Set.mem_singleton_iff.mp hh, ParametricGate.isDefinableIn_iff]
    exact isDefinableMap_congr
      (isDefinableMap_add
        (isDefinableMap_splitLeft S (OMinimalStructure.IsDefinable.univ S (2 + 2)))
        (isDefinableMap_splitRight S (OMinimalStructure.IsDefinable.univ S (2 + 2))))
      fun z _ ↦ by ext i; rw [ParametricGate.jointEval_def]; rfl
  have h2 : ¬ witnessDag.IsSource (Fin.last 2) := by rw [witnessDag_isSource]; simp
  have hpar : ∀ (c : ℝ) (θ : Fin 6 → ℝ) (k : Fin (net.parentDim (Fin.last 2))),
      net.parentState (fun _ ↦ c) θ (Fin.last 2) k = c := fun c θ k ↦ by
    rw [GNeuralNetwork.parentState_def]
    obtain ⟨⟨⟨u, hu⟩, m⟩, hm⟩ := (finsetBlockEquiv (dagParentFinset witnessDag (Fin.last 2))
      (fun w ↦ net.stateDim w)).surjective k
    rw [← hm, finsetBlockConcat_apply_equiv]
    have hu_src : witnessDag.IsSource u :=
      (witnessDag_isSource u).mpr (mem_dagParentFinset_iff.mp hu).1
    rw [GNeuralNetwork.nodeState_of_isSource _ _ _ hu_src, GNeuralNetwork.liftedInput_def]
    have hu2 : u.1 < 2 := (witnessDag_isSource u).mp hu_src
    change ∑ j : Fin 2, (if u.1 = j.1 then (1 : ℝ) else 0) * c = c
    fin_cases u <;> simp [Fin.sum_univ_two] at hu2 ⊢
  have heval : ∀ (c b : ℝ), net.eval (fun _ ↦ c)
      (net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) 0 = 2 * (c + b) := fun c b ↦ by
    have hconst : ∀ k : Fin net.outStateDim, net.outputState (fun _ ↦ c)
        (net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) k = c + b := fun k ↦ by
      rw [GNeuralNetwork.outputState_def]
      obtain ⟨⟨⟨v, hv⟩, j⟩, hk⟩ :=
        (finsetBlockEquiv (dagOutputFinset witnessDag) (fun u ↦ net.stateDim u)).surjective k
      rw [← hk, finsetBlockConcat_apply_equiv]
      have hv2 : v = Fin.last 2 := Finset.mem_singleton.mp (witnessDag_outputFinset ▸ hv)
      have hns : ∀ (w : Fin 3) (hw : w = Fin.last 2) (m : Fin (net.stateDim w)),
          net.nodeState (fun _ ↦ c) (net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) w m = c + b := by
        intro w hw m; subst hw; rw [GNeuralNetwork.nodeState_of_not_isSource _ _ _ h2]
        change net.parentState (fun _ ↦ c) _ (Fin.last 2) _ +
          net.gateParam (net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ b)) (Fin.last 2) h2 _ = c + b
        rw [hpar, GNeuralNetwork.gateParam_packParams]
      exact hns v hv2 j
    have hdim : net.outStateDim = 2 := by
      rw [GNeuralNetwork.outStateDim_def, show net.dag = witnessDag from rfl,
        witnessDag_outputFinset, Finset.sum_singleton, GNeuralNetwork.stateDim_of_not_isSource _ h2]
    rw [GNeuralNetwork.eval_apply]
    simp_rw [GNeuralNetwork.readoutMatrix_packParams, one_mul, hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul, Nat.cast_ofNat]
  let θ₀ := net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ 0)
  let θ₁ := net.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
  refine ⟨{g}, net.eval, h𝔾, isGNeuralNetwork_iff.mpr ⟨by omega, by omega, by omega, net, rfl⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 2, θ₀, fun h ↦ by
      have := congrFun h 0; rw [heval 1 0, heval 2 0] at this; norm_num at this⟩,
    ⟨fun _ ↦ 1, θ₀, θ₁, fun h ↦ by
      have := congrFun h 0; rw [heval 1 0, heval 1 1] at this; norm_num at this⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `DefinablePartialGateDictionary S 𝔾
∧ IsPartialGNeuralNetwork 𝔾 dom_f f` on a proper nonempty definable domain `dom_f ⊂ ℝ^{2 + 6}`
separating both inputs and parameters in every o-minimal structure `S` expanding the real field. -/
theorem exists_nondegenerate_definable_isPartialGNeuralNetwork (S : OMinimalStructure) :
    ∃ (𝔾 : PartialGateDictionary) (dom_f : Set (Fin (2 + 6) → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 6 → ℝ) → (Fin 2 → ℝ)),
      DefinablePartialGateDictionary S 𝔾 ∧ IsPartialGNeuralNetwork 𝔾 dom_f f ∧
      dom_f.Nonempty ∧ dom_f ≠ Set.univ ∧
      (∃ x₁ x₂ θ, Fin.append x₁ θ ∈ dom_f ∧ Fin.append x₂ θ ∈ dom_f ∧ f x₁ θ ≠ f x₂ θ) ∧
      (∃ x θ₁ θ₂, Fin.append x θ₁ ∈ dom_f ∧ Fin.append x θ₂ ∈ dom_f ∧ f x θ₁ ≠ f x θ₂) := by
  let domG : Set (Fin (2 + 2) → ℝ) := {z | 0 < z 0}
  let pnet := witnessAddPartialNet domG
  have hdomG_def : S.IsDefinable domG :=
    (OMinimalStructure.IsDefinable.poly_le S (MvPolynomial.X (0 : Fin (2 + 2))) 0).compl.of_eq
      (by ext z; simp [domG])
  have h𝔾 : DefinablePartialGateDictionary S {witnessAddPartialGate domG} :=
    definablePartialGateDictionary_iff.mpr fun h hh ↦ by
      rw [Set.mem_singleton_iff.mp hh, PartialParametricGate.isDefinableIn_iff]
      exact isDefinableMap_congr
        (isDefinableMap_add (isDefinableMap_splitLeft S hdomG_def)
          (isDefinableMap_splitRight S hdomG_def))
        fun z _ ↦ by ext i; rw [PartialParametricGate.jointEval_def]; rfl
  have h2 : ¬ witnessDag.IsSource (Fin.last 2) := by rw [witnessDag_isSource]; simp
  have h0eq : ∀ (c : ℝ) (θ : Fin 6 → ℝ),
      Fin.append (pnet.parentState (fun _ ↦ c) θ (Fin.last 2) ∘
        Fin.cast (pnet.gate_inDim (Fin.last 2) h2)) (pnet.gateParam θ (Fin.last 2) h2) 0 = c := by
    intro c θ
    change (pnet.parentState (fun _ ↦ c) θ (Fin.last 2) ∘
      Fin.cast (pnet.gate_inDim (Fin.last 2) h2)) ⟨0, by simp [pnet]⟩ = c
    exact witnessAddPartialNet_parentState_const domG c θ _
  have hmem_dom : ∀ (c : ℝ) (θ : Fin 6 → ℝ),
      Fin.append (fun _ : Fin 2 ↦ c) θ ∈ pnet.jointDom ↔ 0 < c := fun c θ ↦ by
    rw [PartialGNeuralNetwork.mem_jointDom_iff]
    simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
    constructor
    · intro hall
      have h2w := (PartialGNeuralNetwork.nodeWellDefined_of_not_isSource pnet _ _ h2).mp
        (hall (Fin.last 2))
      have hpos : 0 < Fin.append
          (pnet.parentState (fun _ ↦ c) θ (Fin.last 2) ∘ Fin.cast (pnet.gate_inDim (Fin.last 2) h2))
          (pnet.gateParam θ (Fin.last 2) h2) 0 := h2w.2
      rwa [h0eq] at hpos
    · intro hc v
      by_cases hv : witnessDag.IsSource v
      · exact (PartialGNeuralNetwork.nodeWellDefined_of_isSource pnet _ _ hv).mpr trivial
      · have hv2 : v = Fin.last 2 := Fin.ext (by
          have := mt (witnessDag_isSource v).mpr hv; have := v.2; simp [Fin.last, pnet] at *; omega)
        have hnode : ∀ (w : Fin 3) (hw : w = Fin.last 2), pnet.nodeWellDefined (fun _ ↦ c) θ w := by
          intro w hw; subst hw
          rw [PartialGNeuralNetwork.nodeWellDefined_of_not_isSource pnet _ _ h2]
          refine ⟨fun u hu ↦ (PartialGNeuralNetwork.nodeWellDefined_of_isSource pnet _ _
            ((witnessDag_isSource u).mpr (mem_dagParentFinset_iff.mp hu).1)).mpr trivial, ?_⟩
          change 0 < Fin.append (pnet.parentState (fun _ ↦ c) θ (Fin.last 2) ∘
            Fin.cast (pnet.gate_inDim (Fin.last 2) h2)) (pnet.gateParam θ (Fin.last 2) h2) 0
          rwa [h0eq]
        exact hnode v hv2
  let θ₀ := pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ 0)
  let θ₁ := pnet.packParams (fun _ _ ↦ 1) (fun _ _ _ ↦ 1)
  refine ⟨{witnessAddPartialGate domG}, pnet.jointDom, pnet.eval, h𝔾,
    isPartialGNeuralNetwork_iff.mpr ⟨by omega, by omega, by omega, pnet, rfl, fun _ _ ↦ rfl⟩,
    ⟨Fin.append (fun _ ↦ 1) θ₀, (hmem_dom 1 θ₀).mpr one_pos⟩,
    fun hEq ↦ lt_irrefl (0 : ℝ) ((hmem_dom 0 θ₀).mp (hEq.symm ▸ Set.mem_univ _)),
    ⟨fun _ ↦ 1, fun _ ↦ 2, θ₀, (hmem_dom 1 θ₀).mpr one_pos, (hmem_dom 2 θ₀).mpr two_pos, fun h ↦ by
      have := congrFun h 0
      rw [witnessAddPartialNet_eval_const domG 1 0,
        witnessAddPartialNet_eval_const domG 2 0] at this
      norm_num at this⟩,
    ⟨fun _ ↦ 1, θ₀, θ₁, (hmem_dom 1 θ₀).mpr one_pos, (hmem_dom 1 θ₁).mpr one_pos, fun h ↦ by
      have := congrFun h 0
      rw [witnessAddPartialNet_eval_const domG 1 0,
        witnessAddPartialNet_eval_const domG 1 1] at this
      norm_num at this⟩⟩

end Papers.arxiv_2605_07097
