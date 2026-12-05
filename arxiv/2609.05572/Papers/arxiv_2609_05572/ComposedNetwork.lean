module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05572.SharingGadget

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Composed Sigmoid Belief Network Architecture

This module constructs the full depth-$3(2^n - 1) + 1$, width-$(n + 1)$ sigmoid belief network
obtained by initializing the top layer near $x_0$ with inverse temperature $w > 0$ and sequentially
composing $M = 2^n - 1$ four-layer sharing gadgets, following Section 2 of Gleb Smirnov's paper
*Deep belief networks are exact* (`arXiv:2609.05572v1`).

## Main declarations

- `Papers.arxiv_2609_05572.initNet`: top-layer initialized 1-layer sigmoid belief network with
  bias $b_N(j) = w x_0(j)$, together with `initNet_visibleDist` and `initNet_ne_xZero_prob_le`.
- `Papers.arxiv_2609_05572.appendGadget`: attaches a 4-layer sharing gadget below the visible
  layer of an existing sigmoid belief network, increasing `numSteps` by $3$ and composing the
  visible distribution with `gadgetKernel` (`appendGadget_visibleDist`).
- `Papers.arxiv_2609_05572.composedNet`: the full composed sigmoid belief network of depth
  $3(2^n - 1) + 1$ (`composedNet_depth`) and maximal layer width $n + 1$ for $n \ge 1$
  (`composedNet_maxWidth_eq`) and $0$ for $n = 0$ (`composedNet_maxWidth_zero`).

## Verification and axioms

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Source file: `main.tex` (`arXiv:2609.05572v1`):
- Section 2 (, lines 459–513): `initNet`, `appendGadget`, `composedNet`,
  `composedNet_depth`, `composedNet_maxWidth_le`, `composedNet_maxWidth_eq`,
  `composedNet_maxWidth_zero`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Top-layer initialization and appending a sharing gadget -/

section NetworkComposition

/-- Single-layer sigmoid belief network ($N = 0$, depth $1$) initialized around $x_0$ with bias
$b_0(j) = w x_0(j)$. -/
@[expose] noncomputable def initNet (n : ℕ) (w : ℝ) : SigmoidBeliefNetwork n where
  numSteps := 0
  dims := fun _ ↦ n
  dims_zero := rfl
  topBias := fun j ↦ w * spinVec (xZero n) j
  weights := fun k ↦ Fin.elim0 k
  biases := fun k ↦ Fin.elim0 k

/-- `initNet n w` has `0` downward steps (depth `1`). -/
@[simp]
lemma initNet_numSteps (n : ℕ) (w : ℝ) : (initNet n w).numSteps = 0 :=
  rfl

/-- Layer dimension of `initNet n w` is identically `n`. -/
@[simp]
lemma initNet_dims (n : ℕ) (w : ℝ) (k : Fin ((initNet n w).numSteps + 1)) :
    (initNet n w).dims k = n :=
  rfl

/-- Top-layer bias of `initNet n w`. -/
lemma initNet_topBias (n : ℕ) (w : ℝ)
    (j : Fin ((initNet n w).dims (Fin.last (initNet n w).numSteps))) :
    (initNet n w).topBias j = w * spinVec (xZero n) j :=
  rfl

/-- Maximal layer width of `initNet n w` is at most `n + 1`. -/
lemma initNet_maxWidth_le (n : ℕ) (w : ℝ) : (initNet n w).maxWidth ≤ n + 1 := by
  rw [SigmoidBeliefNetwork.maxWidth_le_iff]
  exact fun _ ↦ Nat.le_succ n

private lemma pmf_cast_map_apply {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (μ : PMF (Fin d₂ → Bool)) (v : Fin d₁ → Bool) :
    (μ.map (fun u (j : Fin d₁) ↦ u (Fin.cast h j))) v =
      μ (fun j ↦ v (Fin.cast h.symm j)) := by
  subst h
  have hf : (fun (u : Fin d₁ → Bool) (j : Fin d₁) ↦ u (Fin.cast rfl j)) = id := rfl
  rw [hf, PMF.map_id]
  rfl

private lemma visibleDist_eq_of_layerDistFromTop {n : ℕ} (net : SigmoidBeliefNetwork n)
    (hdim : net.dims (net.layerIdxFromTop net.numSteps (le_refl _)) = n)
    (μ : PMF (Fin n → Bool))
    (hdist : net.layerDistFromTop net.numSteps (le_refl _) =
      μ.map (fun v j ↦ v (Fin.cast hdim j))) :
    net.visibleDist = μ := by
  rw [SigmoidBeliefNetwork.visibleDist_def]
  ext z
  rw [pmf_cast_map_apply]
  have h1 := congrFun (congrArg DFunLike.coe hdist)
    (fun j ↦ z (Fin.cast (net.dims_zero.symm.trans (congrArg net.dims
      (Fin.ext (Nat.sub_self net.numSteps))).symm).symm j))
  change (net.layerDistFromTop net.numSteps (le_refl _)) _ = _
  rw [h1, pmf_cast_map_apply]
  congr 1

/-- The visible distribution of `initNet n w` equals
`bernoulliVec (fun j ↦ w * spinVec (xZero n) j)`. -/
lemma initNet_visibleDist (n : ℕ) (w : ℝ) :
    (initNet n w).visibleDist = bernoulliVec (fun j ↦ w * spinVec (xZero n) j) := by
  refine visibleDist_eq_of_layerDistFromTop (initNet n w) rfl _ ?_
  change (initNet n w).layerDistFromTop 0 (Nat.zero_le _) = _
  rw [SigmoidBeliefNetwork.layerDistFromTop_zero]
  rfl

/-- Initialization failure probability $\mathbb{P}(V_N \ne x_0) \le n \sigma(-w)$. -/
lemma initNet_ne_xZero_prob_le (n : ℕ) (w : ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x ≠ xZero n),
      ((initNet n w).visibleDist x).toReal ≤ (n : ℝ) * Real.sigmoid (-w) := by
  rw [initNet_visibleDist]
  refine bernoulliVec_ne_prob_le (fun j ↦ w * spinVec (xZero n) j) (xZero n) fun j ↦ ?_
  have hsq : spinVec (xZero n) j * (w * spinVec (xZero n) j) = w := by
    simp only [spinVec_apply]
    rw [mul_left_comm, ProbabilityTheory.spinVal_mul_self (xZero n j), mul_one]
  rw [hsq, Real.sigmoid_neg]

/-- Layer dimensions obtained by attaching a 4-layer sharing gadget below `net`. -/
@[expose] def appendGadgetDims {n : ℕ} (net : SigmoidBeliefNetwork n) :
    Fin (net.numSteps + 4) → ℕ :=
  fun m ↦
    if hm : m.1 < 3 then
      sharingGadgetDims n ⟨m.1, by omega⟩
    else
      net.dims ⟨m.1 - 3, by omega⟩

private lemma appendGadgetDims_of_lt {n : ℕ} (net : SigmoidBeliefNetwork n)
    (m : Fin (net.numSteps + 4)) (hm : m.1 < 3) :
    appendGadgetDims net m = sharingGadgetDims n ⟨m.1, by omega⟩ := by
  simp [appendGadgetDims, hm]

private lemma appendGadgetDims_of_ge {n : ℕ} (net : SigmoidBeliefNetwork n)
    (m : Fin (net.numSteps + 4)) (hm : 3 ≤ m.1) :
    appendGadgetDims net m = net.dims ⟨m.1 - 3, by omega⟩ := by
  have hn : ¬ m.1 < 3 := by omega
  simp [appendGadgetDims, hn]

private lemma appendGadgetDims_three {n : ℕ} (net : SigmoidBeliefNetwork n) :
    appendGadgetDims net ⟨3, by omega⟩ = n := by
  rw [appendGadgetDims_of_ge net _ (le_refl 3)]
  exact net.dims_zero

private lemma appendGadgetDims_succ_of_lt {n : ℕ} (net : SigmoidBeliefNetwork n)
    (k : Fin (net.numSteps + 3)) (hk : k.1 < 3) :
    appendGadgetDims net k.succ = sharingGadgetDims n (⟨k.1, hk⟩ : Fin 3).succ := by
  by_cases hk2 : k.1 + 1 < 3
  · exact appendGadgetDims_of_lt net k.succ hk2
  · have hk_eq : k.1 = 2 := by omega
    have h3 : k.succ = ⟨3, by omega⟩ := Fin.ext (by simp [hk_eq])
    rw [h3, appendGadgetDims_three]
    simp [hk_eq]

private lemma appendGadgetDims_castSucc_ge {n : ℕ} (net : SigmoidBeliefNetwork n)
    (k : Fin (net.numSteps + 3)) (hk : ¬ k.1 < 3) :
    appendGadgetDims net k.castSucc =
      net.dims (⟨k.1 - 3, by omega⟩ : Fin net.numSteps).castSucc := by
  rw [appendGadgetDims_of_ge net k.castSucc (by simp [Fin.val_castSucc]; omega)]
  rfl

private lemma appendGadgetDims_succ_ge {n : ℕ} (net : SigmoidBeliefNetwork n)
    (k : Fin (net.numSteps + 3)) (hk : ¬ k.1 < 3) :
    appendGadgetDims net k.succ = net.dims (⟨k.1 - 3, by omega⟩ : Fin net.numSteps).succ := by
  rw [appendGadgetDims_of_ge net k.succ (by simp [Fin.val_succ]; omega)]
  congr 1; ext; simp [Fin.val_succ]; omega

/-- Downward weight matrices obtained by prepending the 4-layer sharing gadget below `net`. -/
noncomputable def appendGadgetWeights {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (k : Fin (net.numSteps + 3)) :
    Matrix (Fin (appendGadgetDims net k.castSucc)) (Fin (appendGadgetDims net k.succ)) ℝ :=
  if hk : k.1 < 3 then
    fun r c ↦
      sharingGadgetWeights n x₀ xᵢ p w ⟨k.1, hk⟩
        (Fin.cast (appendGadgetDims_of_lt net k.castSucc hk) r)
        (Fin.cast (appendGadgetDims_succ_of_lt net k hk) c)
  else
    fun r c ↦
      let k' : Fin net.numSteps := ⟨k.1 - 3, by omega⟩
      net.weights k'
        (Fin.cast (appendGadgetDims_castSucc_ge net k hk) r)
        (Fin.cast (appendGadgetDims_succ_ge net k hk) c)

/-- Downward bias vectors obtained by prepending the 4-layer sharing gadget below `net`. -/
noncomputable def appendGadgetBiases {n : ℕ} (net : SigmoidBeliefNetwork n)
    (xᵢ : Fin n → Bool) (p w : ℝ) (k : Fin (net.numSteps + 3)) :
    Fin (appendGadgetDims net k.castSucc) → ℝ :=
  if hk : k.1 < 3 then
    fun r ↦
      sharingGadgetBiases n xᵢ p w ⟨k.1, hk⟩
        (Fin.cast (appendGadgetDims_of_lt net k.castSucc hk) r)
  else
    fun r ↦
      let k' : Fin net.numSteps := ⟨k.1 - 3, by omega⟩
      net.biases k' (Fin.cast (appendGadgetDims_castSucc_ge net k hk) r)

/-- Attaches a 4-layer sharing gadget from `x₀` to `xᵢ` with parameter `p` and inverse
temperature `w` below the visible layer of `net`, adding `3` downward transitions. -/
@[expose] noncomputable def appendGadget {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) : SigmoidBeliefNetwork n where
  numSteps := net.numSteps + 3
  dims := appendGadgetDims net
  dims_zero := by
    simp only [appendGadgetDims, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte]
    exact sharingGadgetDims_zero n
  topBias := fun j ↦
    net.topBias (Fin.cast (by
      dsimp only [appendGadgetDims]
      split_ifs with h
      · simp at h
      · rfl) j)
  weights := appendGadgetWeights net x₀ xᵢ p w
  biases := appendGadgetBiases net xᵢ p w

/-- `appendGadget` increases `numSteps` by `3`. -/
@[simp]
lemma appendGadget_numSteps {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (appendGadget net x₀ xᵢ p w).numSteps = net.numSteps + 3 :=
  rfl

/-- Maximal layer width of `appendGadget net` is bounded by `max net.maxWidth (n + 1)`. -/
lemma appendGadget_maxWidth_le {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (hnet : net.maxWidth ≤ n + 1) :
    (appendGadget net x₀ xᵢ p w).maxWidth ≤ n + 1 := by
  rw [SigmoidBeliefNetwork.maxWidth_le_iff] at hnet ⊢
  intro m
  change appendGadgetDims net m ≤ n + 1
  by_cases hm : m.1 < 3
  · rw [appendGadgetDims_of_lt net m hm]
    have hm4 : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 := by omega
    rcases hm4 with h | h | h
    · have hf : (⟨m.1, by omega⟩ : Fin 4) = 0 := Fin.ext h
      rw [hf]; simp
    · have hf : (⟨m.1, by omega⟩ : Fin 4) = 1 := Fin.ext h
      rw [hf]; simp
    · have hf : (⟨m.1, by omega⟩ : Fin 4) = 2 := Fin.ext h
      rw [hf]; simp
  · have hm_lt : m.1 < net.numSteps + 4 := m.isLt
    rw [appendGadgetDims_of_ge net m (by omega)]
    exact hnet ⟨m.1 - 3, by omega⟩

private lemma bernoulliVec_eq_map_of_logits_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (u₁ : Fin d₁ → ℝ) (u₂ : Fin d₂ → ℝ)
    (hu : ∀ r : Fin d₁, u₁ r = u₂ (Fin.cast hd r)) :
    bernoulliVec u₁ = (bernoulliVec u₂).map (fun u j ↦ u (Fin.cast hd j)) := by
  subst hd
  have hu' : u₁ = u₂ := funext hu
  subst hu'
  have hf : (fun (u : Fin d₁ → Bool) (j : Fin d₁) ↦ u (Fin.cast rfl j)) = id := rfl
  rw [hf, PMF.map_id]

private lemma stepKernel_eq_map_of_weights_biases_eq {n₁ n₂ : ℕ}
    (net₁ : SigmoidBeliefNetwork n₁) (net₂ : SigmoidBeliefNetwork n₂)
    (k₁ : Fin net₁.numSteps) (k₂ : Fin net₂.numSteps)
    (hr : net₁.dims k₁.castSucc = net₂.dims k₂.castSucc)
    (hc : net₁.dims k₁.succ = net₂.dims k₂.succ)
    (hw : ∀ row col,
      net₁.weights k₁ row col = net₂.weights k₂ (Fin.cast hr row) (Fin.cast hc col))
    (hb : ∀ row, net₁.biases k₁ row = net₂.biases k₂ (Fin.cast hr row))
    (v : Fin (net₁.dims k₁.succ) → Bool) :
    net₁.stepKernel k₁ v =
      (net₂.stepKernel k₂ (fun j ↦ v (Fin.cast hc.symm j))).map
        (fun u j ↦ u (Fin.cast hr j)) := by
  rw [SigmoidBeliefNetwork.stepKernel_def, SigmoidBeliefNetwork.stepKernel_def]
  refine bernoulliVec_eq_map_of_logits_eq hr _ _ fun r ↦ ?_
  rw [SigmoidBeliefNetwork.preActivation_apply, SigmoidBeliefNetwork.preActivation_apply, hb r]
  congr 1
  unfold Matrix.mulVec dotProduct
  dsimp only
  refine Fintype.sum_equiv (Fin.castOrderIso hc).toEquiv _ _ fun c ↦ ?_
  rw [hw r c]
  have hspin : spinVec v c =
      spinVec (fun j ↦ v (Fin.cast hc.symm j)) (Fin.cast hc c) :=
    congrArg ProbabilityTheory.spinVal (congrArg v (Fin.ext rfl))
  rw [hspin]
  rfl

private lemma layerDistFromTop_succ_of_map {n d d' : ℕ} (net : SigmoidBeliefNetwork n)
    (m : ℕ) (hm : m + 1 ≤ net.numSteps)
    (hd : net.dims (net.layerIdxFromTop m (Nat.le_of_succ_le hm)) = d)
    (hdim : net.dims (net.layerIdxFromTop (m + 1) hm) = d')
    (μ : PMF (Fin d → Bool))
    (hprev : net.layerDistFromTop m (Nat.le_of_succ_le hm) =
      μ.map (fun v j ↦ v (Fin.cast hd j)))
    (K : (Fin d → Bool) → PMF (Fin d' → Bool))
    (hstep : ∀ v : Fin d → Bool,
      let k : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
      have hsucc : net.dims k.succ = d :=
        (congrArg net.dims (Fin.ext (by
          rw [SigmoidBeliefNetwork.layerIdxFromTop_def]; simp [k]; omega))).trans hd
      have hcast : net.dims k.castSucc = d' :=
        (congrArg net.dims (Fin.ext (by
          rw [SigmoidBeliefNetwork.layerIdxFromTop_def]; simp [k]))).trans hdim
      net.stepKernel k (fun j ↦ v (Fin.cast hsucc j)) =
        (K v).map (fun u j ↦ u (Fin.cast hcast j))) :
    net.layerDistFromTop (m + 1) hm = (μ.bind K).map (fun u j ↦ u (Fin.cast hdim j)) := by
  rw [SigmoidBeliefNetwork.layerDistFromTop_succ, hprev]
  dsimp only
  rw [PMF.bind_map]
  let k : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
  have hsucc : net.dims k.succ = d :=
    (congrArg net.dims (Fin.ext (by
      rw [SigmoidBeliefNetwork.layerIdxFromTop_def]; simp [k]; omega))).trans hd
  have hcast : net.dims k.castSucc = d' :=
    (congrArg net.dims (Fin.ext (by
      rw [SigmoidBeliefNetwork.layerIdxFromTop_def]; simp [k]))).trans hdim
  have hbind :
      (μ.bind fun x ↦ net.stepKernel k (fun j ↦ x (Fin.cast hsucc j))) =
      (μ.bind K).map (fun u j ↦ u (Fin.cast hcast j)) := by
    rw [PMF.map_bind]
    exact congrArg (PMF.bind μ) (funext hstep)
  change PMF.map _ (μ.bind fun x ↦ net.stepKernel k (fun j ↦ x (Fin.cast hsucc j))) = _
  rw [hbind, PMF.map_comp]
  rfl

private lemma appendGadget_layerIdxFromTop_ge {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (m : ℕ) (hm : m ≤ net.numSteps)
    (hm' : m ≤ (appendGadget net x₀ xᵢ p w).numSteps) :
    (appendGadget net x₀ xᵢ p w).dims ((appendGadget net x₀ xᵢ p w).layerIdxFromTop m hm') =
      net.dims (net.layerIdxFromTop m hm) := by
  change appendGadgetDims net ⟨(net.numSteps + 3) - m, _⟩ = net.dims ⟨net.numSteps - m, _⟩
  rw [appendGadgetDims_of_ge net _ (by simp; omega)]
  congr 1; ext; simp; omega

private lemma appendGadget_layerDistFromTop_le {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ net.numSteps) (hm' : m ≤ (appendGadget net x₀ xᵢ p w).numSteps),
      (appendGadget net x₀ xᵢ p w).layerDistFromTop m hm' =
        (net.layerDistFromTop m hm).map
          (fun v j ↦ v (Fin.cast (appendGadget_layerIdxFromTop_ge net x₀ xᵢ p w m hm hm') j))
  | 0, hm, hm' => by
    ext v
    rw [SigmoidBeliefNetwork.layerDistFromTop_zero, SigmoidBeliefNetwork.layerDistFromTop_zero,
      pmf_cast_map_apply, pmf_cast_map_apply, pmf_cast_map_apply]
    have htop :
        (appendGadget net x₀ xᵢ p w).dims (Fin.last (appendGadget net x₀ xᵢ p w).numSteps) =
          net.dims (Fin.last net.numSteps) := by
      change appendGadgetDims net (Fin.last (net.numSteps + 3)) = net.dims (Fin.last net.numSteps)
      rw [appendGadgetDims_of_ge net _ (by simp)]
      congr 1
    have hber :
        bernoulliVec (appendGadget net x₀ xᵢ p w).topBias =
          (bernoulliVec net.topBias).map (fun v j ↦ v (Fin.cast htop j)) := by
      refine bernoulliVec_eq_map_of_logits_eq htop _ _ fun j ↦ ?_
      change net.topBias _ = net.topBias _
      congr 1
    rw [hber, pmf_cast_map_apply]
    rfl
  | m + 1, hm, hm' => by
    have hm0 := Nat.le_of_succ_le hm
    have hm0' := Nat.le_of_succ_le hm'
    have hdim_m := appendGadget_layerIdxFromTop_ge net x₀ xᵢ p w m hm0 hm0'
    have hdim_m1 := appendGadget_layerIdxFromTop_ge net x₀ xᵢ p w (m + 1) hm hm'
    rw [SigmoidBeliefNetwork.layerDistFromTop_succ (net := net) m hm]
    dsimp only
    let kB : Fin net.numSteps := ⟨net.numSteps - (m + 1), by omega⟩
    have hsuccB : kB.succ = net.layerIdxFromTop m hm0 :=
      Fin.ext (by rw [SigmoidBeliefNetwork.layerIdxFromTop_def]; dsimp [kB]; omega)
    have hstep := layerDistFromTop_succ_of_map (appendGadget net x₀ xᵢ p w) m hm' hdim_m hdim_m1
      (net.layerDistFromTop m hm0) (appendGadget_layerDistFromTop_le net x₀ xᵢ p w m hm0 hm0')
      (fun v ↦ net.stepKernel kB (fun j ↦ v (Fin.cast (congrArg net.dims hsuccB) j)))
      (fun v ↦ by
        let kA : Fin (appendGadget net x₀ xᵢ p w).numSteps :=
          ⟨(appendGadget net x₀ xᵢ p w).numSteps - (m + 1), by omega⟩
        have hnot : ¬ kA.1 < 3 := by dsimp [kA]; omega
        have hkA_eq :
            (⟨kA.1 - 3, by have hklt : kA.1 < net.numSteps + 3 := kA.isLt; omega⟩ :
              Fin net.numSteps) = kB := by
          ext; dsimp [kA, kB]; omega
        have hcast : (appendGadget net x₀ xᵢ p w).dims kA.castSucc = net.dims kB.castSucc := by
          rw [← hkA_eq]; exact appendGadgetDims_castSucc_ge net ⟨kA.1, kA.isLt⟩ hnot
        have hsucc : (appendGadget net x₀ xᵢ p w).dims kA.succ = net.dims kB.succ := by
          rw [← hkA_eq]; exact appendGadgetDims_succ_ge net ⟨kA.1, kA.isLt⟩ hnot
        have hwt : ∀ (k' : Fin net.numSteps)
            (hk' : (⟨kA.1 - 3, by have hklt : kA.1 < net.numSteps + 3 := kA.isLt; omega⟩ :
              Fin net.numSteps) = k')
            (hr : (appendGadget net x₀ xᵢ p w).dims kA.castSucc = net.dims k'.castSucc)
            (hc : (appendGadget net x₀ xᵢ p w).dims kA.succ = net.dims k'.succ)
            row col,
            (appendGadget net x₀ xᵢ p w).weights kA row col =
              net.weights k' (Fin.cast hr row) (Fin.cast hc col) := by
          rintro k' rfl hr hc row col
          change appendGadgetWeights net x₀ xᵢ p w ⟨kA.1, kA.isLt⟩ row col = _
          dsimp only [appendGadgetWeights]; simp only [hnot, ↓reduceDIte]; rfl
        have hbi : ∀ (k' : Fin net.numSteps)
            (hk' : (⟨kA.1 - 3, by have hklt : kA.1 < net.numSteps + 3 := kA.isLt; omega⟩ :
              Fin net.numSteps) = k')
            (hr : (appendGadget net x₀ xᵢ p w).dims kA.castSucc = net.dims k'.castSucc)
            row,
            (appendGadget net x₀ xᵢ p w).biases kA row = net.biases k' (Fin.cast hr row) := by
          rintro k' rfl hr row
          change appendGadgetBiases net xᵢ p w ⟨kA.1, kA.isLt⟩ row = _
          dsimp only [appendGadgetBiases]; simp only [hnot, ↓reduceDIte]; rfl
        exact stepKernel_eq_map_of_weights_biases_eq
          (appendGadget net x₀ xᵢ p w) net kA kB hcast hsucc
          (hwt kB hkA_eq hcast hsucc)
          (hbi kB hkA_eq hcast)
          (fun j ↦ v (Fin.cast _ j)))
    rw [hstep, PMF.map_comp]
    rfl

private lemma appendGadget_layerIdxFromTop_lt {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (m : ℕ) (hm1 : net.numSteps < m)
    (hm2 : m ≤ (appendGadget net x₀ xᵢ p w).numSteps) :
    (appendGadget net x₀ xᵢ p w).dims ((appendGadget net x₀ xᵢ p w).layerIdxFromTop m hm2) =
      sharingGadgetDims n ⟨(net.numSteps + 3) - m, by
        have hm2' : m ≤ net.numSteps + 3 := hm2
        omega⟩ := by
  have hm2' : m ≤ net.numSteps + 3 := hm2
  change appendGadgetDims net ⟨(net.numSteps + 3) - m, _⟩ = _
  exact appendGadgetDims_of_lt net _ (by simp; omega)

private lemma appendGadget_gadgetStep_eq {n d₁ d₂ : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (k : Fin (appendGadget net x₀ xᵢ p w).numSteps)
    (k₀ : Fin (sharingGadget n x₀ xᵢ p w).numSteps) (hk₀ : k.1 = k₀.1)
    (h1 : (appendGadget net x₀ xᵢ p w).dims k.succ = d₁)
    (h2 : (appendGadget net x₀ xᵢ p w).dims k.castSucc = d₂)
    (hs1 : (sharingGadget n x₀ xᵢ p w).dims k₀.succ = d₁)
    (hs2 : (sharingGadget n x₀ xᵢ p w).dims k₀.castSucc = d₂)
    (K : (Fin d₁ → Bool) → PMF (Fin d₂ → Bool))
    (hK : ∀ v : Fin d₁ → Bool,
      (sharingGadget n x₀ xᵢ p w).stepKernel k₀ (fun j ↦ v (Fin.cast hs1 j)) =
        (K v).map (fun u j ↦ u (Fin.cast hs2 j)))
    (v : Fin d₁ → Bool) :
    (appendGadget net x₀ xᵢ p w).stepKernel k (fun j ↦ v (Fin.cast h1 j)) =
      (K v).map (fun u j ↦ u (Fin.cast h2 j)) := by
  have hk : k.1 < 3 := hk₀ ▸ k₀.isLt
  obtain rfl : k₀ = ⟨k.1, hk⟩ := Fin.ext hk₀.symm
  let k' : Fin (sharingGadget n x₀ xᵢ p w).numSteps := ⟨k.1, hk⟩
  have hcast : (appendGadget net x₀ xᵢ p w).dims k.castSucc =
      (sharingGadget n x₀ xᵢ p w).dims k'.castSucc :=
    appendGadgetDims_of_lt net k.castSucc hk
  have hsucc : (appendGadget net x₀ xᵢ p w).dims k.succ =
      (sharingGadget n x₀ xᵢ p w).dims k'.succ :=
    appendGadgetDims_succ_of_lt net ⟨k.1, k.isLt⟩ hk
  have hstep := stepKernel_eq_map_of_weights_biases_eq
    (appendGadget net x₀ xᵢ p w) (sharingGadget n x₀ xᵢ p w) k k' hcast hsucc
    (fun row col ↦ by
      rw [sharingGadget_weights]
      change appendGadgetWeights net x₀ xᵢ p w ⟨k.1, k.isLt⟩ row col = _
      dsimp only [appendGadgetWeights]; simp only [hk, ↓reduceDIte]; rfl)
    (fun row ↦ by
      rw [sharingGadget_biases]
      change appendGadgetBiases net xᵢ p w ⟨k.1, k.isLt⟩ row = _
      dsimp only [appendGadgetBiases]; simp only [hk, ↓reduceDIte]; rfl)
    (fun j ↦ v (Fin.cast h1 j))
  have hv : (fun j ↦ v (Fin.cast h1 (Fin.cast hsucc.symm j))) =
      fun j ↦ v (Fin.cast hs1 j) := rfl
  rw [hstep, hv, hK v, PMF.map_comp]
  rfl

/-- Attaching `sharingGadget n x₀ xᵢ p w` below `net` composes `net.visibleDist` with
`gadgetKernel n x₀ xᵢ p w`. -/
theorem appendGadget_visibleDist {n : ℕ} (net : SigmoidBeliefNetwork n)
    (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (appendGadget net x₀ xᵢ p w).visibleDist =
      net.visibleDist.bind (gadgetKernel n x₀ xᵢ p w) := by
  have hm0 : net.numSteps ≤ (appendGadget net x₀ xᵢ p w).numSteps := Nat.le_add_right _ 3
  have hm1 : net.numSteps + 1 ≤ (appendGadget net x₀ xᵢ p w).numSteps :=
    Nat.add_le_add_left (by decide) _
  have hm2 : net.numSteps + 2 ≤ (appendGadget net x₀ xᵢ p w).numSteps :=
    Nat.add_le_add_left (by decide) _
  have hm3 : net.numSteps + 3 ≤ (appendGadget net x₀ xᵢ p w).numSteps := le_refl _
  have hdim_base :
      (appendGadget net x₀ xᵢ p w).dims
          ((appendGadget net x₀ xᵢ p w).layerIdxFromTop net.numSteps hm0) = n :=
    (appendGadget_layerIdxFromTop_ge net x₀ xᵢ p w net.numSteps (le_refl _) hm0).trans (by
      have h0 : net.layerIdxFromTop net.numSteps (le_refl _) = 0 :=
        Fin.ext (Nat.sub_self net.numSteps)
      rw [h0, net.dims_zero])
  have hbase :
      (appendGadget net x₀ xᵢ p w).layerDistFromTop net.numSteps hm0 =
        net.visibleDist.map (fun v j ↦ v (Fin.cast hdim_base j)) := by
    have hle := appendGadget_layerDistFromTop_le net x₀ xᵢ p w net.numSteps (le_refl _) hm0
    ext w₀
    rw [hle, pmf_cast_map_apply, pmf_cast_map_apply, SigmoidBeliefNetwork.visibleDist_def,
      pmf_cast_map_apply]
    rfl
  have hdim2 :
      (appendGadget net x₀ xᵢ p w).dims
          ((appendGadget net x₀ xᵢ p w).layerIdxFromTop (net.numSteps + 1) hm1) = n + 1 :=
    (appendGadget_layerIdxFromTop_lt net x₀ xᵢ p w (net.numSteps + 1) (by omega) hm1).trans
      (by convert sharingGadgetDims_two n; omega)
  have hstep2 :
      (appendGadget net x₀ xᵢ p w).layerDistFromTop (net.numSteps + 1) hm1 =
        (net.visibleDist.bind (gadgetStep2 n x₀ w)).map (fun v j ↦ v (Fin.cast hdim2 j)) :=
    layerDistFromTop_succ_of_map _ net.numSteps hm1 hdim_base hdim2 _ hbase _ fun x ↦
      appendGadget_gadgetStep_eq net x₀ xᵢ p w _
        (⟨2, by rw [sharingGadget_numSteps]; decide⟩ : Fin (sharingGadget n x₀ xᵢ p w).numSteps)
        (by change (net.numSteps + 3) - (net.numSteps + 1) = 2; omega)
        _ _ (by simp) (by simp) _
        (sharingGadget_stepKernel_two n x₀ xᵢ p w) x
  have hdim1 :
      (appendGadget net x₀ xᵢ p w).dims
          ((appendGadget net x₀ xᵢ p w).layerIdxFromTop (net.numSteps + 2) hm2) = n + 1 :=
    (appendGadget_layerIdxFromTop_lt net x₀ xᵢ p w (net.numSteps + 2) (by omega) hm2).trans
      (by convert sharingGadgetDims_one n; omega)
  have hstep1 :
      (appendGadget net x₀ xᵢ p w).layerDistFromTop (net.numSteps + 2) hm2 =
        (net.visibleDist.bind fun x ↦ (gadgetStep2 n x₀ w x).bind (gadgetStep1 n p w)).map
          (fun v j ↦ v (Fin.cast hdim1 j)) := by
    have h :
        (appendGadget net x₀ xᵢ p w).layerDistFromTop (net.numSteps + 2) hm2 =
          ((net.visibleDist.bind (gadgetStep2 n x₀ w)).bind (gadgetStep1 n p w)).map
            (fun v j ↦ v (Fin.cast hdim1 j)) :=
      layerDistFromTop_succ_of_map _ (net.numSteps + 1) hm2 hdim2 hdim1 _ hstep2 _ fun h1 ↦
        appendGadget_gadgetStep_eq net x₀ xᵢ p w _
          (⟨1, by rw [sharingGadget_numSteps]; decide⟩ :
            Fin (sharingGadget n x₀ xᵢ p w).numSteps)
          (by change (net.numSteps + 3) - (net.numSteps + 2) = 1; omega)
          _ _ (by simp) (by simp) _
          (sharingGadget_stepKernel_one n x₀ xᵢ p w) h1
    rwa [PMF.bind_bind] at h
  have hdim0 :
      (appendGadget net x₀ xᵢ p w).dims
          ((appendGadget net x₀ xᵢ p w).layerIdxFromTop (net.numSteps + 3) hm3) = n :=
    (appendGadget_layerIdxFromTop_lt net x₀ xᵢ p w (net.numSteps + 3) (by omega) hm3).trans
      (by convert sharingGadgetDims_zero n; omega)
  have hstep0 :
      (appendGadget net x₀ xᵢ p w).layerDistFromTop (net.numSteps + 3) hm3 =
        (net.visibleDist.bind (gadgetKernel n x₀ xᵢ p w)).map
          (fun v j ↦ v (Fin.cast hdim0 j)) := by
    have h :
        (appendGadget net x₀ xᵢ p w).layerDistFromTop (net.numSteps + 3) hm3 =
          ((net.visibleDist.bind fun x ↦
              (gadgetStep2 n x₀ w x).bind (gadgetStep1 n p w)).bind
            (gadgetStep0 n xᵢ w)).map (fun v j ↦ v (Fin.cast hdim0 j)) :=
      layerDistFromTop_succ_of_map _ (net.numSteps + 2) hm3 hdim1 hdim0 _ hstep1 _ fun h2 ↦
        appendGadget_gadgetStep_eq net x₀ xᵢ p w _
          (⟨0, by rw [sharingGadget_numSteps]; decide⟩ :
            Fin (sharingGadget n x₀ xᵢ p w).numSteps)
          (by change (net.numSteps + 3) - (net.numSteps + 3) = 0; omega)
          _ _ (by simp) (by simp) _
          (sharingGadget_stepKernel_zero n x₀ xᵢ p w) h2
    have hgk :
        ((net.visibleDist.bind fun x ↦ (gadgetStep2 n x₀ w x).bind (gadgetStep1 n p w)).bind
          (gadgetStep0 n xᵢ w)) = net.visibleDist.bind (gadgetKernel n x₀ xᵢ p w) := by
      rw [PMF.bind_bind]
      refine bind_congr (m := PMF) fun x ↦ ?_
      rw [gadgetKernel_def, PMF.bind_bind]
    rwa [hgk] at h
  exact visibleDist_eq_of_layerDistFromTop (appendGadget net x₀ xᵢ p w) hdim0 _ hstep0

end NetworkComposition

/-! ### Full composed network architecture and depth/width formulas -/

section FullComposedNetwork

/-- Prefix network composing the first `k` sharing gadgets (`0 ≤ k ≤ 2 ^ n - 1`) below `initNet`. -/
@[expose] noncomputable def composedNetPrefix (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    (k : ℕ) → k ≤ 2 ^ n - 1 → SigmoidBeliefNetwork n
  | 0, _ => initNet n w
  | k + 1, hk =>
      appendGadget (composedNetPrefix n p w k (Nat.le_of_succ_le hk))
        (xZero n) (xTarget n ⟨k, hk⟩) (p ⟨k, hk⟩) w

/-- Full composed sigmoid belief network of depth `3 * (2 ^ n - 1) + 1` and maximal width at most
`n + 1` approximating `iteratedSharing n p` at inverse temperature `w`. -/
@[expose] noncomputable def composedNet (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    SigmoidBeliefNetwork n :=
  composedNetPrefix n p w (2 ^ n - 1) (le_refl _)

private lemma composedNetPrefix_numSteps (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n - 1), (composedNetPrefix n p w k hk).numSteps = 3 * k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [composedNetPrefix]
      rw [appendGadget_numSteps, composedNetPrefix_numSteps n p w k (Nat.le_of_succ_le hk)]
      omega

/-- The composed network has `3 * (2 ^ n - 1)` downward transitions. -/
@[simp]
lemma composedNet_numSteps (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    (composedNet n p w).numSteps = 3 * (2 ^ n - 1) :=
  composedNetPrefix_numSteps n p w (2 ^ n - 1) (le_refl _)

/-- The composed network has depth `3 * (2 ^ n - 1) + 1`. -/
@[simp]
lemma composedNet_depth (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    (composedNet n p w).depth = 3 * (2 ^ n - 1) + 1 := by
  rw [SigmoidBeliefNetwork.depth_def, composedNet_numSteps]

private lemma composedNetPrefix_maxWidth_le (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n - 1), (composedNetPrefix n p w k hk).maxWidth ≤ n + 1
  | 0, _ => initNet_maxWidth_le n w
  | k + 1, hk =>
      appendGadget_maxWidth_le _ _ _ _ _
        (composedNetPrefix_maxWidth_le n p w k (Nat.le_of_succ_le hk))

/-- Maximal layer width of `composedNet n p w` is at most `n + 1`. -/
lemma composedNet_maxWidth_le (n : ℕ) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    (composedNet n p w).maxWidth ≤ n + 1 :=
  composedNetPrefix_maxWidth_le n p w (2 ^ n - 1) (le_refl _)

/-- For `1 ≤ n`, the maximal layer width of `composedNet n p w` is `n + 1`. -/
lemma composedNet_maxWidth_eq {n : ℕ} (hn : 1 ≤ n) (p : Fin (2 ^ n - 1) → ℝ) (w : ℝ) :
    (composedNet n p w).maxWidth = n + 1 := by
  refine le_antisymm (composedNet_maxWidth_le n p w) ?_
  have hpow : 2 ≤ 2 ^ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using h1
  let m := 2 ^ n - 2
  have hm : m + 1 = 2 ^ n - 1 := by omega
  have hge : n + 1 ≤ (composedNetPrefix n p w (m + 1) (by omega)).maxWidth := by
    rw [SigmoidBeliefNetwork.maxWidth_def]
    let netPrev := composedNetPrefix n p w m (by omega)
    let netCur := appendGadget netPrev (xZero n) (xTarget n ⟨m, by omega⟩) (p ⟨m, by omega⟩) w
    let idx : Fin (netCur.numSteps + 1) := ⟨1, by dsimp [netCur]; omega⟩
    have hdim : netCur.dims idx = n + 1 := by
      change appendGadgetDims netPrev ⟨1, by omega⟩ = n + 1
      rw [appendGadgetDims_of_lt _ _ (by simp)]
      rfl
    rw [← hdim]
    exact Finset.le_sup (f := netCur.dims) (Finset.mem_univ idx)
  have hpref : composedNet n p w = composedNetPrefix n p w (m + 1) (by omega) := by
    unfold composedNet
    congr 1
    exact hm.symm
  rw [hpref]
  exact hge

/-- For `n = 0`, the maximal layer width of `composedNet 0 p w` is `0`. -/
lemma composedNet_maxWidth_zero (p : Fin (2 ^ 0 - 1) → ℝ) (w : ℝ) :
    (composedNet 0 p w).maxWidth = 0 := by
  rw [SigmoidBeliefNetwork.maxWidth_def]
  have hdims : (composedNet 0 p w).dims = fun _ ↦ 0 := rfl
  rw [hdims]
  simp

end FullComposedNetwork

end Papers.arxiv_2609_05572
