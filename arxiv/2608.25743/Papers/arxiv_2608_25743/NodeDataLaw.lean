module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Per-Neuron Joint Initialization and Pruning Product Law

This module proves that the joint random weight initialization (`IsUniformWeightInit`) and
independent uniform `r`-subset pruning (`IsUniformPruneLaw`) form a product probability measure
indexed by hidden neuron coordinates `(l, i) : Fin L × Fin r_n`:

- `NodeData`, `NodeWeightType`, and measurable layer casts (`castNodeDataZero`, `castNodeDataSucc`,
  `uncastNodeDataZero`, `uncastNodeDataSucc`).
- `nodeDataOf`, `measurable_nodeDataOf`, `nodeDataLaw`, `isProbabilityMeasure_nodeDataLaw`.
- `nodeDataOf_law`: `μ.map (fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) = Measure.pi (nodeDataLaw ...)`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.1 (Proof of Lemma , Step 2, lines 1734–1740): independence across all
  hidden nodes `(l, i)` of initial weights, biases, and active parent masks.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

section NodeDataLaw

/-- Node data at neuron `(l, i)` in hidden layer `l < L` and index `i : Fin r_n`:
- for `l = 0`: `(w_in : Fin d → ℝ, b_in : ℝ)`;
- for `l > 0`: `(mask : Finset (Fin r_n), w_hid : Fin r_n → ℝ, b_hid : ℝ)`. -/
@[expose] def NodeData (d r_n l : ℕ) : Type :=
  if l = 0 then (Fin d → ℝ) × ℝ
  else Finset (Fin r_n) × (Fin r_n → ℝ) × ℝ

instance instMeasurableSpaceNodeData (d r_n l : ℕ) :
    MeasurableSpace (NodeData d r_n l) := by
  dsimp [NodeData]
  split_ifs <;> infer_instance

@[expose] instance instNonemptyNodeData (d r_n l : ℕ) : Nonempty (NodeData d r_n l) := by
  dsimp [NodeData]
  split_ifs
  · exact ⟨(0, 0)⟩
  · exact ⟨(∅, 0, 0)⟩

noncomputable instance instDecidableEqNodeData (d r_n l : ℕ) :
    DecidableEq (NodeData d r_n l) := by
  dsimp [NodeData]
  split_ifs <;> exact Classical.decEq _

/-- Weight-and-bias pair type at hidden layer `l` (input `(w, b)` for `l = 0`, hidden `(w, b)`
for `l > 0`). -/
abbrev NodeWeightType (d r_n l : ℕ) : Type :=
  if l = 0 then (Fin d → ℝ) × ℝ else (Fin r_n → ℝ) × ℝ

instance instMeasurableSpaceNodeWeightType (d r_n l : ℕ) :
    MeasurableSpace (NodeWeightType d r_n l) := by
  dsimp [NodeWeightType]
  split_ifs <;> infer_instance

@[expose] instance instNonemptyNodeWeightType (d r_n l : ℕ) :
    Nonempty (NodeWeightType d r_n l) := by
  dsimp [NodeWeightType]
  split_ifs <;> exact ⟨(0, 0)⟩

/-- Cast layer-0 input weight/bias pair into `NodeData d r_n l`. -/
@[expose] def castNodeDataZero {d r_n l : ℕ} (hl : l = 0) :
    (Fin d → ℝ) × ℝ → NodeData d r_n l :=
  match l, hl with | 0, rfl => id

/-- Cast positive-layer mask/weight/bias triple into `NodeData d r_n l`. -/
@[expose] def castNodeDataSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    Finset (Fin r_n) × (Fin r_n → ℝ) × ℝ → NodeData d r_n l :=
  match l, hl with | _ + 1, rfl => id

/-- Uncast layer-0 `NodeData d r_n l` into an input weight/bias pair. -/
@[expose] def uncastNodeDataZero {d r_n l : ℕ} (hl : l = 0) :
    NodeData d r_n l → (Fin d → ℝ) × ℝ :=
  match l, hl with | 0, rfl => id

/-- Uncast positive-layer `NodeData d r_n l` into a mask/weight/bias triple. -/
@[expose] def uncastNodeDataSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    NodeData d r_n l → Finset (Fin r_n) × (Fin r_n → ℝ) × ℝ :=
  match l, hl with | _ + 1, rfl => id

private lemma measurable_castNodeDataZero {d r_n l : ℕ} (hl : l = 0) :
    Measurable (castNodeDataZero (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

private lemma measurable_castNodeDataSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    Measurable (castNodeDataSucc (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

/-- Cast layer-0 input weight/bias pair into `NodeWeightType d r_n l`. -/
@[expose] def castNodeWeightZero {d r_n l : ℕ} (hl : l = 0) :
    (Fin d → ℝ) × ℝ → NodeWeightType d r_n l :=
  match l, hl with | 0, rfl => id

/-- Cast positive-layer hidden weight/bias pair into `NodeWeightType d r_n l`. -/
@[expose] def castNodeWeightSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    (Fin r_n → ℝ) × ℝ → NodeWeightType d r_n l :=
  match l, hl with | _ + 1, rfl => id

/-- Uncast layer-0 `NodeWeightType d r_n l` into an input weight/bias pair. -/
@[expose] def uncastNodeWeightZero {d r_n l : ℕ} (hl : l = 0) :
    NodeWeightType d r_n l → (Fin d → ℝ) × ℝ :=
  match l, hl with | 0, rfl => id

/-- Uncast positive-layer `NodeWeightType d r_n l` into a hidden weight/bias pair. -/
@[expose] def uncastNodeWeightSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    NodeWeightType d r_n l → (Fin r_n → ℝ) × ℝ :=
  match l, hl with | _ + 1, rfl => id

private lemma measurable_castNodeWeightZero {d r_n l : ℕ} (hl : l = 0) :
    Measurable (castNodeWeightZero (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

private lemma measurable_castNodeWeightSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    Measurable (castNodeWeightSucc (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

private lemma measurable_uncastNodeWeightZero {d r_n l : ℕ} (hl : l = 0) :
    Measurable (uncastNodeWeightZero (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

private lemma measurable_uncastNodeWeightSucc {d r_n l l' : ℕ} (hl : l = l' + 1) :
    Measurable (uncastNodeWeightSucc (d := d) (r_n := r_n) hl) := by
  subst hl; exact measurable_id

private lemma castNodeDataZero_uncast {d r_n l : ℕ} (hl₁ hl₂ : l = 0)
    (x : (Fin d → ℝ) × ℝ) :
    castNodeDataZero (d := d) (r_n := r_n) hl₁
      (uncastNodeWeightZero (r_n := r_n) hl₁ (castNodeWeightZero (r_n := r_n) hl₂ x)) =
      castNodeDataZero (r_n := r_n) hl₂ x := by
  subst hl₁; rfl

private lemma castNodeDataSucc_uncast {d r_n l l₁ l₂ : ℕ} (hl₁ : l = l₁ + 1)
    (hl₂ : l = l₂ + 1) (m : Finset (Fin r_n)) (wb : (Fin r_n → ℝ) × ℝ) :
    castNodeDataSucc (d := d) (r_n := r_n) hl₁
      (m, uncastNodeWeightSucc (d := d) hl₁ (castNodeWeightSucc (d := d) hl₂ wb)) =
      castNodeDataSucc (d := d) (r_n := r_n) hl₂ (m, wb) := by
  subst hl₁
  obtain rfl : l₁ = l₂ := by omega
  rfl

/-- Extract per-neuron incoming weights, bias, and active parent mask from `(w0, mask)`. -/
@[expose] def nodeDataOf {d L r_n : ℕ} (w0 : WeightVec d L r_n) (mask : PruneMask L r_n)
    (p : Fin L × Fin r_n) : NodeData d r_n p.1.val :=
  if hl : p.1.val = 0 then
    castNodeDataZero hl (fun j ↦ w0 (WeightIdx.inputW p.2 j), w0 (WeightIdx.inputB p.2))
  else
    have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
    have hlt : p.1.val - 1 < L - 1 := by omega
    castNodeDataSucc hl_succ
      (mask ⟨p.1.val - 1, hlt⟩ p.2,
        fun k ↦ w0 (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k),
        w0 (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2))

lemma measurable_nodeDataOf {d L r_n : ℕ} (p : Fin L × Fin r_n) :
    Measurable (fun wm : WeightVec d L r_n × PruneMask L r_n ↦ nodeDataOf wm.1 wm.2 p) := by
  have hpi : ∀ e : WeightIdx d L r_n,
      Measurable (fun wm : WeightVec d L r_n × PruneMask L r_n ↦ wm.1 e) := fun e ↦
    ((continuous_apply e).comp
      (PiLp.continuous_ofLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ))).measurable.comp
      measurable_fst
  dsimp [nodeDataOf]
  by_cases hl : p.1.val = 0
  · simp only [hl, ↓reduceDIte]
    have hm : Measurable (fun wm : WeightVec d L r_n × PruneMask L r_n ↦
        (fun j ↦ wm.1 (WeightIdx.inputW p.2 j), wm.1 (WeightIdx.inputB p.2))) :=
      Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ hpi (WeightIdx.inputW p.2 j))
        (hpi (WeightIdx.inputB p.2))
    exact (measurable_castNodeDataZero hl).comp hm
  · simp only [hl, ↓reduceDIte]
    have hlt : p.1.val - 1 < L - 1 := by omega
    have hm_mask : Measurable (fun wm : WeightVec d L r_n × PruneMask L r_n ↦
        wm.2 ⟨p.1.val - 1, hlt⟩ p.2) := by
      have hm1 : Measurable (fun m : PruneMask L r_n ↦ m ⟨p.1.val - 1, hlt⟩ p.2) :=
        (measurable_pi_apply p.2).comp (measurable_pi_apply (⟨p.1.val - 1, hlt⟩ : Fin (L - 1)))
      exact hm1.comp measurable_snd
    have hm : Measurable (fun wm : WeightVec d L r_n × PruneMask L r_n ↦
        (wm.2 ⟨p.1.val - 1, hlt⟩ p.2,
          fun k ↦ wm.1 (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k),
          wm.1 (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2))) :=
      Measurable.prodMk hm_mask
        (Measurable.prodMk (measurable_pi_iff.mpr fun k ↦
            hpi (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k))
          (hpi (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2)))
    exact (measurable_castNodeDataSucc (by omega : p.1.val = (p.1.val - 1) + 1)).comp hm

private noncomputable def nodeWeightLaw (d r_n l : ℕ) (A B : ℝ) :
    Measure (NodeWeightType d r_n l) :=
  match l with
  | 0 =>
    Measure.map (castNodeWeightZero rfl)
      ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A))
  | _ + 1 =>
    Measure.map (castNodeWeightSucc rfl)
      ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))

/-- Marginal probability measure of `NodeData d r_n l` at layer `l`. -/
@[expose] noncomputable def nodeDataLaw (d r_n r l : ℕ) (A B : ℝ) :
    Measure (NodeData d r_n l) :=
  match l with
  | 0 =>
    Measure.map (castNodeDataZero rfl)
      ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A))
  | _ + 1 =>
    Measure.map (castNodeDataSucc rfl)
      ((uniformSubsetMeasure r_n r).prod
        ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B)))

private lemma isProbabilityMeasure_nodeWeightLaw {d r_n l : ℕ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    IsProbabilityMeasure (nodeWeightLaw d r_n l A B) := by
  have := isProbabilityMeasure_uniformIccMeasure hA
  have := isProbabilityMeasure_uniformIccMeasure hB
  cases l with
  | zero =>
    dsimp [nodeWeightLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_castNodeWeightZero rfl).aemeasurable).mpr inferInstance
  | succ _ =>
    dsimp [nodeWeightLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_castNodeWeightSucc rfl).aemeasurable).mpr inferInstance

lemma isProbabilityMeasure_nodeDataLaw {d r_n r l : ℕ} {A B : ℝ}
    (hr : r ≤ r_n) (hA : 0 < A) (hB : 0 < B) :
    IsProbabilityMeasure (nodeDataLaw d r_n r l A B) := by
  have := isProbabilityMeasure_uniformIccMeasure hA
  have := isProbabilityMeasure_uniformIccMeasure hB
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  cases l with
  | zero =>
    dsimp [nodeDataLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_castNodeDataZero rfl).aemeasurable).mpr inferInstance
  | succ _ =>
    dsimp [nodeDataLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_castNodeDataSucc rfl).aemeasurable).mpr inferInstance

private lemma nodeWeightLaw_zero_eq {d r_n l : ℕ} {A B : ℝ} (hp : l = 0) :
    nodeWeightLaw d r_n l A B = Measure.map (castNodeWeightZero hp)
      ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) := by
  subst hp; rfl

private lemma nodeDataLaw_zero_eq {d r_n r l : ℕ} {A B : ℝ} (hp : l = 0) :
    nodeDataLaw d r_n r l A B = Measure.map (castNodeDataZero hp)
      ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) := by
  subst hp; rfl

private lemma nodeWeightLaw_succ_eq {d r_n l l' : ℕ} {A B : ℝ} (hp : l = l' + 1) :
    nodeWeightLaw d r_n l A B = Measure.map (castNodeWeightSucc hp)
      ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B)) := by
  subst hp; rfl

private lemma nodeDataLaw_succ_eq {d r_n r l l' : ℕ} {A B : ℝ} (hp : l = l' + 1) :
    nodeDataLaw d r_n r l A B = Measure.map (castNodeDataSucc hp)
      ((uniformSubsetMeasure r_n r).prod
        ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))) := by
  subst hp; rfl

private noncomputable def maskPadLaw (r_n r l : ℕ) : Measure (Finset (Fin r_n)) :=
  match l with
  | 0 => Measure.dirac ∅
  | _ + 1 => uniformSubsetMeasure r_n r

private lemma isProbabilityMeasure_maskPadLaw {r_n r l : ℕ} (hr : r ≤ r_n) :
    IsProbabilityMeasure (maskPadLaw r_n r l) := by
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  cases l with
  | zero => dsimp [maskPadLaw]; infer_instance
  | succ _ => dsimp [maskPadLaw]; infer_instance

private lemma maskPadLaw_zero_eq {r_n r l : ℕ} (hp : l = 0) :
    maskPadLaw r_n r l = Measure.dirac ∅ := by
  subst hp; rfl

private lemma maskPadLaw_succ_eq {r_n r l l' : ℕ} (hp : l = l' + 1) :
    maskPadLaw r_n r l = uniformSubsetMeasure r_n r := by
  subst hp; rfl

private def blockWOf {d L r_n : ℕ} (p : Fin L × Fin r_n) (w : WeightVec d L r_n) :
    NodeWeightType d r_n p.1.val :=
  if hl : p.1.val = 0 then
    castNodeWeightZero hl (fun j ↦ w (WeightIdx.inputW p.2 j), w (WeightIdx.inputB p.2))
  else
    have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
    have hlt : p.1.val - 1 < L - 1 := by omega
    castNodeWeightSucc hl_succ
      (fun k ↦ w (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k),
        w (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2))

private lemma measurable_blockWOf {d L r_n : ℕ} (p : Fin L × Fin r_n) :
    Measurable (blockWOf (d := d) (L := L) (r_n := r_n) p) := by
  have hpi : ∀ e : WeightIdx d L r_n, Measurable (fun w : WeightVec d L r_n ↦ w e) := fun e ↦
    ((continuous_apply e).comp (PiLp.continuous_ofLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ))).measurable
  by_cases hl : p.1.val = 0
  · have hEq : blockWOf (d := d) (L := L) (r_n := r_n) p = fun w ↦
        castNodeWeightZero hl (fun j ↦ w (WeightIdx.inputW p.2 j), w (WeightIdx.inputB p.2)) := by
      funext w; simp [blockWOf, hl]
    rw [hEq]
    exact (measurable_castNodeWeightZero hl).comp
      ((measurable_pi_iff.mpr fun j ↦ hpi (WeightIdx.inputW p.2 j)).prodMk
        (hpi (WeightIdx.inputB p.2)))
  · have hlt : p.1.val - 1 < L - 1 := by omega
    have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
    have hEq : blockWOf (d := d) (L := L) (r_n := r_n) p = fun w ↦
        castNodeWeightSucc hl_succ
          (fun k ↦ w (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k),
            w (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2)) := by
      funext w; simp [blockWOf, hl]
    rw [hEq]
    exact (measurable_castNodeWeightSucc hl_succ).comp
      ((measurable_pi_iff.mpr fun k ↦ hpi (WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k)).prodMk
        (hpi (WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2)))

private lemma nodeDataOf_weight_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d L r_n : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {w0 : Ω → WeightVec d L r_n}
    (hw0 : IsUniformWeightInit μ A B w0) :
    μ.map (fun ω p ↦ blockWOf p (w0 ω)) =
      Measure.pi fun p ↦ nodeWeightLaw d r_n p.1.val A B := by
  have := isProbabilityMeasure_uniformIccMeasure hA
  have := isProbabilityMeasure_uniformIccMeasure hB
  have := hw0.2.2.1.isProbabilityMeasure
  have hm_w0 : Measurable (fun ω (e : WeightIdx d L r_n) ↦ w0 ω e) :=
    measurable_pi_iff.mpr fun e ↦
      (((continuous_apply e).comp
        (PiLp.continuous_ofLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ))).measurable).comp hw0.1
  have hpiW := hw0.2.2.1.map_fun_eq_pi_map (f := fun (e : WeightIdx d L r_n) (ω : Ω) ↦ w0 ω e)
    fun e ↦ (measurable_pi_apply e |>.comp hm_w0).aemeasurable
  let νE : WeightIdx d L r_n → Measure ℝ := fun e ↦
    match e with
    | .inputW _ _ => uniformIccMeasure A
    | .inputB _ => uniformIccMeasure A
    | .hiddenW _ _ _ => uniformIccMeasure B
    | .hiddenB _ _ => uniformIccMeasure B
    | .outputW _ => μ.map (fun ω ↦ w0 ω e)
  have hνE_eq : ∀ e : WeightIdx d L r_n, μ.map (fun ω ↦ w0 ω e) = νE e := fun e ↦ by
    cases e with
    | inputW i j => exact hw0.2.2.2.1 i j
    | inputB i => exact hw0.2.2.2.2.1 i
    | hiddenW l i k => exact hw0.2.2.2.2.2.1 l i k
    | hiddenB l i => exact hw0.2.2.2.2.2.2 l i
    | outputW k => rfl
  have hνE_prob : ∀ e : WeightIdx d L r_n, IsProbabilityMeasure (νE e) := fun e ↦ by
    rw [← hνE_eq e]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply e |>.comp hm_w0).aemeasurable).mpr inferInstance
  have hpiW' : μ.map (fun ω (e : WeightIdx d L r_n) ↦ w0 ω e) = Measure.pi νE := by
    rw [hpiW]
    congr 1; funext e; exact hνE_eq e
  let tagOf : WeightIdx d L r_n → Option (Fin L × Fin r_n) := fun e ↦
    match e with
    | .inputW i _ => if h : 0 < L then some (⟨0, h⟩, i) else none
    | .inputB i => if h : 0 < L then some (⟨0, h⟩, i) else none
    | .hiddenW l i _ => some (⟨l.val + 1, by omega⟩, i)
    | .hiddenB l i => some (⟨l.val + 1, by omega⟩, i)
    | .outputW _ => none
  let νF : (opt : Option (Fin L × Fin r_n)) →
      Measure ({e : WeightIdx d L r_n // tagOf e = opt} → ℝ) := fun opt ↦
    Measure.pi fun (e : {e : WeightIdx d L r_n // tagOf e = opt}) ↦ νE e.1
  have hmp_fib : MeasurePreserving
      (fun (x : WeightIdx d L r_n → ℝ) (opt : Option (Fin L × Fin r_n))
        (e : {e : WeightIdx d L r_n // tagOf e = opt}) ↦ x e.1)
      (Measure.pi νE) (Measure.pi νF) :=
    TauCeti.measurePreserving_pi_fiberwise tagOf νE νF fun _ ↦ MeasurePreserving.id _
  let eDrop : (Fin L × Fin r_n) ↪ Option (Fin L × Fin r_n) := ⟨some, Option.some_injective _⟩
  have hmp_emb := TauCeti.measurePreserving_pi_comp_embedding νF eDrop
  let extract : (p : Fin L × Fin r_n) →
      ({e : WeightIdx d L r_n // tagOf e = some p} → ℝ) → NodeWeightType d r_n p.1.val := fun p v ↦
    if hl : p.1.val = 0 then
      castNodeWeightZero hl
        (have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
        (fun j ↦ v ⟨WeightIdx.inputW p.2 j, by
            dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
            exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩,
          v ⟨WeightIdx.inputB p.2, by
            dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
            exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩))
    else
      castNodeWeightSucc (by omega : p.1.val = (p.1.val - 1) + 1)
        (have hlt : p.1.val - 1 < L - 1 := by omega
        (fun k ↦ v ⟨WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k,
            congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩,
          v ⟨WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2,
            congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩))
  have hextract_mp : ∀ p : Fin L × Fin r_n,
      MeasurePreserving (extract p) (νF (some p)) (nodeWeightLaw d r_n p.1.val A B) := fun p ↦ by
    by_cases hl : p.1.val = 0
    · have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
      let eIn : Fin d ⊕ Unit → {e : WeightIdx d L r_n // tagOf e = some p} := fun s ↦
        match s with
        | .inl j => ⟨WeightIdx.inputW p.2 j, by
            dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
            exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩
        | .inr () => ⟨WeightIdx.inputB p.2, by
            dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
            exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩
      have heIn_bij : Function.Bijective eIn := by
        constructor
        · rintro (j₁ | ⟨⟩) (j₂ | ⟨⟩) h
          · exact congrArg Sum.inl (by injection (Subtype.ext_iff.mp h))
          · exact False.elim (by injection (Subtype.ext_iff.mp h))
          · exact False.elim (by injection (Subtype.ext_iff.mp h))
          · rfl
        · rintro ⟨e, he⟩
          cases e with
          | inputW i' j' =>
            dsimp [tagOf] at he; simp only [hL0, ↓reduceDIte] at he
            have hi : i' = p.2 := congrArg Prod.snd (Option.some.inj he)
            subst hi; exact ⟨.inl j', rfl⟩
          | inputB i' =>
            dsimp [tagOf] at he; simp only [hL0, ↓reduceDIte] at he
            have hi : i' = p.2 := congrArg Prod.snd (Option.some.inj he)
            subst hi; exact ⟨.inr (), rfl⟩
          | hiddenW l' i' k' =>
            exfalso
            have h0 : l'.val + 1 = p.1.val :=
              congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            omega
          | hiddenB l' i' =>
            exfalso
            have h0 : l'.val + 1 = p.1.val :=
              congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            omega
          | outputW _ => cases he
      let eEquiv := Equiv.ofBijective eIn heIn_bij
      have hmp_c := (measurePreserving_piCongrLeft
        (fun e : {e : WeightIdx d L r_n // tagOf e = some p} ↦ νE e.1) eEquiv).symm
      have hmp_sum := measurePreserving_sumPiEquivProdPi (fun s : Fin d ⊕ Unit ↦ νE (eIn s).1)
      let μFunUnit := Measure.pi (fun _ : Unit ↦ uniformIccMeasure A)
      have hmp_uniq : MeasurePreserving
          (Prod.map (id : (Fin d → ℝ) → (Fin d → ℝ)) (fun f : Unit → ℝ ↦ f ()))
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod μFunUnit)
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) :=
        (MeasurePreserving.id _).prod (measurePreserving_funUnique (uniformIccMeasure A) Unit)
      have hcast_mp : MeasurePreserving
          (castNodeWeightZero (d := d) (r_n := r_n) hl)
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A))
          (nodeWeightLaw d r_n p.1.val A B) := by
        refine ⟨measurable_castNodeWeightZero (d := d) (r_n := r_n) hl, ?_⟩
        rw [nodeWeightLaw_zero_eq hl]
      have hmp_tot := hcast_mp.comp ((hmp_uniq.comp hmp_sum).comp hmp_c)
      have hmeas_ext : Measurable (extract p) := by
        have hm0 : Measurable (fun v : {e : WeightIdx d L r_n // tagOf e = some p} → ℝ ↦
            (fun j ↦ v ⟨WeightIdx.inputW p.2 j, by
                dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
                exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩,
              v ⟨WeightIdx.inputB p.2, by
                dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
                exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩)) :=
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
        have heq_f : extract p =
            (castNodeWeightZero hl) ∘ (fun v : {e : WeightIdx d L r_n // tagOf e = some p} → ℝ ↦
              (fun j ↦ v ⟨WeightIdx.inputW p.2 j, by
                  dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
                  exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩,
                v ⟨WeightIdx.inputB p.2, by
                  dsimp [tagOf]; simp only [hL0, ↓reduceDIte]
                  exact congrArg some (Prod.ext (Fin.ext hl.symm) rfl)⟩)) := by
          ext v; dsimp [extract]; simp [hl]
        rw [heq_f]
        exact (measurable_castNodeWeightZero hl).comp hm0
      refine hmp_tot.congr hmeas_ext (ae_of_all _ fun v ↦ ?_)
      simp only [Function.comp_apply, extract, hl, ↓reduceDIte]
      congr 1
    · have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
      have hlt : p.1.val - 1 < L - 1 := by omega
      let eHid : Fin r_n ⊕ Unit → {e : WeightIdx d L r_n // tagOf e = some p} := fun s ↦
        match s with
        | .inl k => ⟨WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k,
            congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩
        | .inr () => ⟨WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2,
            congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩
      have heHid_bij : Function.Bijective eHid := by
        constructor
        · rintro (k₁ | ⟨⟩) (k₂ | ⟨⟩) h
          · exact congrArg Sum.inl (by injection (Subtype.ext_iff.mp h))
          · exact False.elim (by injection (Subtype.ext_iff.mp h))
          · exact False.elim (by injection (Subtype.ext_iff.mp h))
          · rfl
        · rintro ⟨e, he⟩
          cases e with
          | inputW _ _ =>
            exfalso
            have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
            dsimp [tagOf] at he; simp only [hL0, ↓reduceDIte] at he
            have h0 : 0 = p.1.val := congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            omega
          | inputB _ =>
            exfalso
            have hL0 : 0 < L := lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
            dsimp [tagOf] at he; simp only [hL0, ↓reduceDIte] at he
            have h0 : 0 = p.1.val := congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            omega
          | hiddenW l'' i' k' =>
            have hl'' : l''.val + 1 = p.1.val :=
              congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            have hi : i' = p.2 := congrArg Prod.snd (Option.some.inj he)
            have hl_eq : l'' = ⟨p.1.val - 1, hlt⟩ := Fin.ext (by dsimp only; omega)
            subst hi; subst hl_eq; exact ⟨.inl k', rfl⟩
          | hiddenB l'' i' =>
            have hl'' : l''.val + 1 = p.1.val :=
              congrArg Fin.val (congrArg Prod.fst (Option.some.inj he))
            have hi : i' = p.2 := congrArg Prod.snd (Option.some.inj he)
            have hl_eq : l'' = ⟨p.1.val - 1, hlt⟩ := Fin.ext (by dsimp only; omega)
            subst hi; subst hl_eq; exact ⟨.inr (), rfl⟩
          | outputW _ => cases he
      let eEquiv := Equiv.ofBijective eHid heHid_bij
      have hmp_c := (measurePreserving_piCongrLeft
        (fun e : {e : WeightIdx d L r_n // tagOf e = some p} ↦ νE e.1) eEquiv).symm
      have hmp_sum := measurePreserving_sumPiEquivProdPi (fun s : Fin r_n ⊕ Unit ↦ νE (eHid s).1)
      let μFunUnit := Measure.pi (fun _ : Unit ↦ uniformIccMeasure B)
      have hmp_uniq : MeasurePreserving
          (Prod.map (id : (Fin r_n → ℝ) → (Fin r_n → ℝ)) (fun f : Unit → ℝ ↦ f ()))
          ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod μFunUnit)
          ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B)) :=
        (MeasurePreserving.id _).prod (measurePreserving_funUnique (uniformIccMeasure B) Unit)
      have hcast_mp : MeasurePreserving
          (castNodeWeightSucc (d := d) (r_n := r_n) hl_succ)
          ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))
          (nodeWeightLaw d r_n p.1.val A B) := by
        refine ⟨measurable_castNodeWeightSucc hl_succ, ?_⟩
        rw [nodeWeightLaw_succ_eq hl_succ]
      have hmp_tot := hcast_mp.comp ((hmp_uniq.comp hmp_sum).comp hmp_c)
      have hmeas_ext : Measurable (extract p) := by
        have hm0 : Measurable (fun v : {e : WeightIdx d L r_n // tagOf e = some p} → ℝ ↦
            (fun k ↦ v ⟨WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k,
                congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩,
              v ⟨WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2,
                congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩)) :=
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
        have heq_f : extract p =
            (castNodeWeightSucc hl_succ) ∘
              (fun v : {e : WeightIdx d L r_n // tagOf e = some p} → ℝ ↦
                (fun k ↦ v ⟨WeightIdx.hiddenW ⟨p.1.val - 1, hlt⟩ p.2 k,
                    congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩,
                  v ⟨WeightIdx.hiddenB ⟨p.1.val - 1, hlt⟩ p.2,
                    congrArg some (Prod.ext (Fin.ext (by simp only; omega)) rfl)⟩)) := by
          ext v; dsimp [extract]; simp [hl]
        rw [heq_f]
        exact (measurable_castNodeWeightSucc hl_succ).comp hm0
      refine hmp_tot.congr hmeas_ext (ae_of_all _ fun v ↦ ?_)
      simp only [Function.comp_apply, extract, hl, ↓reduceDIte]
      congr 1
  have : ∀ p : Fin L × Fin r_n, IsProbabilityMeasure (nodeWeightLaw d r_n p.1.val A B) :=
    fun p ↦ isProbabilityMeasure_nodeWeightLaw hA hB
  have hmp_map : MeasurePreserving (fun y p ↦ extract p (y p))
      (Measure.pi fun p ↦ νF (some p))
      (Measure.pi fun p ↦ nodeWeightLaw d r_n p.1.val A B) :=
    measurePreserving_pi _ _ hextract_mp
  have hcomp := (hmp_map.comp (hmp_emb.comp hmp_fib))
  have hfun_eq : (fun ω p ↦ blockWOf p (w0 ω)) =
      ((fun (y : (p : Fin L × Fin r_n) → ({e : WeightIdx d L r_n // tagOf e = some p} → ℝ)) p ↦
          extract p (y p)) ∘
        (fun (x : (opt : Option (Fin L × Fin r_n)) →
            ({e : WeightIdx d L r_n // tagOf e = opt} → ℝ)) i ↦ x (eDrop i)) ∘
        (fun (x : WeightIdx d L r_n → ℝ) opt (e : {e : WeightIdx d L r_n // tagOf e = opt}) ↦
          x e.1)) ∘
        (fun ω e ↦ w0 ω e) := by
    funext ω p
    dsimp only [Function.comp_apply, blockWOf, extract]
  have heq_map : Measure.map (fun ω p ↦ blockWOf p (w0 ω)) μ =
      Measure.map ((fun (y : (p : Fin L × Fin r_n) →
            ({e : WeightIdx d L r_n // tagOf e = some p} → ℝ)) p ↦ extract p (y p)) ∘
          (fun (x : (opt : Option (Fin L × Fin r_n)) →
              ({e : WeightIdx d L r_n // tagOf e = opt} → ℝ)) i ↦ x (eDrop i)) ∘
          (fun (x : WeightIdx d L r_n → ℝ) opt (e : {e : WeightIdx d L r_n // tagOf e = opt}) ↦
            x e.1))
        (Measure.map (fun ω e ↦ w0 ω e) μ) := by
    rw [hfun_eq, ← Measure.map_map hcomp.measurable hm_w0]
  rw [heq_map, hpiW', hcomp.map_eq]

private def maskPadOf {L r_n : ℕ} (p : Fin L × Fin r_n) (mask : PruneMask L r_n) :
    Finset (Fin r_n) :=
  if hp : p.1.val = 0 then ∅ else mask ⟨p.1.val - 1, by omega⟩ p.2

private lemma measurable_maskPadOf {L r_n : ℕ} (p : Fin L × Fin r_n) :
    Measurable (maskPadOf (L := L) (r_n := r_n) p) := by
  by_cases hp : p.1.val = 0
  · have hEq : maskPadOf (L := L) (r_n := r_n) p = fun _ ↦ ∅ := by
      funext _; simp [maskPadOf, hp]
    rw [hEq]; exact measurable_const
  · have hEq : maskPadOf (L := L) (r_n := r_n) p = fun mask ↦
        mask ⟨p.1.val - 1, by omega⟩ p.2 := by
      funext _; simp [maskPadOf, hp]
    rw [hEq]
    exact (measurable_pi_apply p.2).comp
      (measurable_pi_apply (⟨p.1.val - 1, by omega⟩ : Fin (L - 1)))

private lemma pi_dirac_empty (r_n : ℕ) :
    Measure.pi (fun _ : Fin r_n ↦ (Measure.dirac (∅ : Finset (Fin r_n)))) =
      Measure.dirac (fun _ : Fin r_n ↦ (∅ : Finset (Fin r_n))) := by
  have : ∀ _ : Fin r_n, IsProbabilityMeasure (Measure.dirac (∅ : Finset (Fin r_n))) :=
    fun _ ↦ inferInstance
  refine Measure.pi_eq (μ := fun _ : Fin r_n ↦ Measure.dirac (∅ : Finset (Fin r_n)))
    fun s hs ↦ ?_
  classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.indicator_apply, Pi.one_apply]
  by_cases h : ∀ i : Fin r_n, (∅ : Finset (Fin r_n)) ∈ s i
  · simp [h, Measure.dirac_apply' _ (hs _)]
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [ite_eq_right_iff.mpr (fun ha ↦ absurd (ha i₀) hi₀),
      Finset.prod_eq_zero (Finset.mem_univ i₀)]
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

private lemma prod_dirac_left_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (μ : Measure β) [SigmaFinite μ] :
    (Measure.dirac a).prod μ = Measure.map (fun b : β ↦ (a, b)) μ := by
  refine Measure.prod_eq (μ := Measure.dirac a) (ν := μ) fun s t hs ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  by_cases ha : a ∈ s
  · have hpre : (fun b : β ↦ (a, b)) ⁻¹' s ×ˢ t = t := by
      ext b; simp [ha]
    rw [hpre, Measure.dirac_apply' _ hs, Set.indicator_of_mem ha, Pi.one_apply, one_mul]
  · have hpre : (fun b : β ↦ (a, b)) ⁻¹' s ×ˢ t = ∅ := by
      ext b; simp [ha]
    rw [hpre, measure_empty, Measure.dirac_apply' _ hs, Set.indicator_of_notMem ha, zero_mul]

private lemma nodeDataOf_mask_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L r_n r : ℕ} (hL : 1 ≤ L) (hr : r ≤ r_n)
    {mask : Ω → PruneMask L r_n} (hm : IsUniformPruneLaw μ r mask) :
    μ.map (fun ω p ↦ maskPadOf p (mask ω)) =
      Measure.pi fun p : Fin L × Fin r_n ↦ maskPadLaw r_n r p.1.val := by
  have := hm.2.2.1.isProbabilityMeasure
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  have hm_m : Measurable (fun ω (q : Fin (L - 1) × Fin r_n) ↦ mask ω q.1 q.2) := by
    refine measurable_pi_iff.mpr fun q ↦ ?_
    have h1 : Measurable (fun m : PruneMask L r_n ↦ m q.1 q.2) :=
      (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
    exact h1.comp hm.1
  have hpiM := hm.2.2.1.map_fun_eq_pi_map (f := fun (q : Fin (L - 1) × Fin r_n) ω ↦ mask ω q.1 q.2)
    fun q ↦ (measurable_pi_apply q |>.comp hm_m).aemeasurable
  have hpiM' : μ.map (fun ω (q : Fin (L - 1) × Fin r_n) ↦ mask ω q.1 q.2) =
      Measure.pi fun _ : Fin (L - 1) × Fin r_n ↦ uniformSubsetMeasure r_n r := by
    rw [hpiM]
    congr 1; funext q; exact hm.2.2.2 q.1 q.2
  let eIdx : Fin L × Fin r_n ≃ Fin r_n ⊕ (Fin (L - 1) × Fin r_n) :=
    { toFun := fun p ↦ if hp : p.1.val = 0 then .inl p.2 else .inr (⟨p.1.val - 1, by omega⟩, p.2)
      invFun := fun s ↦ match s with
        | .inl i => (⟨0, hL⟩, i)
        | .inr (l', i) => (⟨l'.val + 1, by omega⟩, i)
      left_inv := fun ⟨⟨l, hl⟩, i⟩ ↦ by
        cases l with
        | zero => simp
        | succ l' => simp
      right_inv := fun s ↦ by
        rcases s with i | ⟨⟨l', hl'⟩, i⟩
        · simp
        · simp }
  let νSum : Fin r_n ⊕ (Fin (L - 1) × Fin r_n) → Measure (Finset (Fin r_n)) := fun s ↦
    match s with
    | .inl _ => Measure.dirac ∅
    | .inr _ => uniformSubsetMeasure r_n r
  have : ∀ s, IsProbabilityMeasure (νSum s) := fun s ↦ by
    rcases s with _ | _ <;> dsimp [νSum] <;> infer_instance
  let sumFn : (Fin (L - 1) × Fin r_n → Finset (Fin r_n)) →
      (Fin r_n ⊕ (Fin (L - 1) × Fin r_n) → Finset (Fin r_n)) :=
    fun m s ↦ match s with | .inl _ => ∅ | .inr q => m q
  have hm_sum : Measurable sumFn := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    rcases s with i | q
    · exact measurable_const
    · exact measurable_pi_apply q
  have hmp_sum : MeasurePreserving sumFn
      (Measure.pi fun _ : Fin (L - 1) × Fin r_n ↦ uniformSubsetMeasure r_n r)
      (Measure.pi νSum) := by
    let νL : Fin r_n → Measure (Finset (Fin r_n)) := fun _ ↦ Measure.dirac ∅
    let νR : Fin (L - 1) × Fin r_n → Measure (Finset (Fin r_n)) :=
      fun _ ↦ uniformSubsetMeasure r_n r
    have hconst_mp : MeasurePreserving
        (fun x : (Fin (L - 1) × Fin r_n) → Finset (Fin r_n) ↦
          ((fun _ : Fin r_n ↦ (∅ : Finset (Fin r_n))), x))
        (Measure.pi νR) ((Measure.pi νL).prod (Measure.pi νR)) := by
      rw [show Measure.pi νL = Measure.dirac (fun _ : Fin r_n ↦ (∅ : Finset (Fin r_n))) from
        pi_dirac_empty r_n]
      exact ⟨(measurable_const.prodMk measurable_id),
        (prod_dirac_left_eq (fun _ : Fin r_n ↦ (∅ : Finset (Fin r_n))) (Measure.pi νR)).symm⟩
    have heSum_mp := (measurePreserving_sumPiEquivProdPi νSum).symm
    have htot := heSum_mp.comp hconst_mp
    refine htot.congr hm_sum (ae_of_all _ fun m ↦ ?_)
    ext s; rcases s with i | q <;> rfl
  let νPi : Fin L × Fin r_n → Measure (Finset (Fin r_n)) :=
    fun p ↦ maskPadLaw r_n r p.1.val
  have hν_eq : ∀ p, νSum (eIdx p) = νPi p := fun p ↦ by
    dsimp [νSum, νPi, eIdx]
    by_cases hp : p.1.val = 0
    · rw [maskPadLaw_zero_eq hp]; simp [hp]
    · rw [maskPadLaw_succ_eq (by omega : p.1.val = (p.1.val - 1) + 1)]; simp [hp]
  have hmp_congr := (measurePreserving_piCongrLeft νSum eIdx).symm
  let extFn : (Fin (L - 1) × Fin r_n → Finset (Fin r_n)) →
      (Fin L × Fin r_n → Finset (Fin r_n)) := fun m p ↦
    if hp : p.1.val = 0 then ∅ else m (⟨p.1.val - 1, by omega⟩, p.2)
  have hm_tot : Measurable extFn := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    by_cases hp : p.1.val = 0
    · have hpt : (fun m : Fin (L - 1) × Fin r_n → Finset (Fin r_n) ↦ extFn m p) = fun _ ↦ ∅ :=
        funext fun _ ↦ by simp [extFn, hp]
      rw [hpt]; exact measurable_const
    · have hlt : p.1.val - 1 < L - 1 := by omega
      have hpt : (fun m : Fin (L - 1) × Fin r_n → Finset (Fin r_n) ↦ extFn m p) =
          fun m ↦ m ((⟨p.1.val - 1, hlt⟩, p.2) : Fin (L - 1) × Fin r_n) :=
        funext fun _ ↦ by simp [extFn, hp]
      rw [hpt]
      exact measurable_pi_apply (a := ((⟨p.1.val - 1, hlt⟩, p.2) : Fin (L - 1) × Fin r_n))
  have htot : MeasurePreserving extFn
      (Measure.pi fun _ : Fin (L - 1) × Fin r_n ↦ uniformSubsetMeasure r_n r)
      (Measure.pi νPi) := by
    have hcomp_s := (hmp_congr.comp hmp_sum).congr hm_tot (ae_of_all _ fun m ↦ by
      ext p a
      dsimp [eIdx, extFn, sumFn, Function.comp_apply, MeasurableEquiv.piCongrLeft]
      by_cases hp : p.1.val = 0 <;> simp [hp])
    convert hcomp_s using 2; funext p; exact (hν_eq p).symm
  have hfun_eq : (fun ω p ↦ maskPadOf p (mask ω)) =
      extFn ∘ (fun ω q ↦ mask ω q.1 q.2) := by
    ext ω p
    dsimp [extFn, maskPadOf, Function.comp_apply]
    rfl
  rw [hfun_eq, ← Measure.map_map htot.measurable hm_m, hpiM', htot.map_eq]

private def combineWeightMask {d L r_n : ℕ} (p : Fin L × Fin r_n)
    (wm : NodeWeightType d r_n p.1.val × Finset (Fin r_n)) : NodeData d r_n p.1.val :=
  if hl : p.1.val = 0 then
    castNodeDataZero hl (uncastNodeWeightZero hl wm.1)
  else
    castNodeDataSucc (by omega : p.1.val = (p.1.val - 1) + 1)
      (wm.2, uncastNodeWeightSucc (by omega : p.1.val = (p.1.val - 1) + 1) wm.1)

private lemma measurable_combineWeightMask {d L r_n : ℕ} (p : Fin L × Fin r_n) :
    Measurable (combineWeightMask (d := d) (L := L) (r_n := r_n) p) := by
  by_cases hl : p.1.val = 0
  · have hEq : combineWeightMask (d := d) (L := L) (r_n := r_n) p = fun wm ↦
        castNodeDataZero hl (uncastNodeWeightZero hl wm.1) := by
      funext wm; simp [combineWeightMask, hl]
    rw [hEq]
    exact (measurable_castNodeDataZero hl).comp
      ((measurable_uncastNodeWeightZero hl).comp measurable_fst)
  · have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
    have hEq : combineWeightMask (d := d) (L := L) (r_n := r_n) p = fun wm ↦
        castNodeDataSucc hl_succ (wm.2, uncastNodeWeightSucc hl_succ wm.1) := by
      funext wm; simp [combineWeightMask, hl]
    rw [hEq]
    exact (measurable_castNodeDataSucc hl_succ).comp
      (measurable_snd.prodMk ((measurable_uncastNodeWeightSucc hl_succ).comp measurable_fst))

private lemma measurePreserving_piZip_fin :
    ∀ (m : ℕ) (α β : Fin m → Type*)
      [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
      (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ i, Measure (β i))
      [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)],
      MeasurePreserving (fun q : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (q.1 i, q.2 i))
        ((Measure.pi μ₁).prod (Measure.pi μ₂)) (Measure.pi fun i ↦ (μ₁ i).prod (μ₂ i))
  | 0, α, β, _, _, μ₁, μ₂, _, _ => by
    have hm : Measurable (fun q : (∀ i : Fin 0, α i) × (∀ i : Fin 0, β i) ↦
        fun i ↦ (q.1 i, q.2 i)) :=
      measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
    refine ⟨hm, ?_⟩
    refine (Measure.pi_eq (μ := fun i : Fin 0 ↦ (μ₁ i).prod (μ₂ i)) fun s _ ↦ ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i ↦ Fin.elim0 i)]
    have hpre : (fun q : (∀ i : Fin 0, α i) × (∀ i : Fin 0, β i) ↦ fun i ↦ (q.1 i, q.2 i)) ⁻¹'
        (Set.univ.pi s) = Set.univ := by
      ext q; simp
    rw [hpre, Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.measure_univ]
  | m + 1, α, β, _, _, μ₁, μ₂, _, _ => by
    have : SFinite (Measure.pi fun j : Fin m ↦ μ₁ j.succ) := inferInstance
    have : SFinite (Measure.pi fun j : Fin m ↦ μ₂ j.succ) := inferInstance
    have : SFinite ((μ₁ 0).prod (Measure.pi fun j : Fin m ↦ μ₁ j.succ)) := inferInstance
    have : SFinite ((μ₂ 0).prod (Measure.pi fun j : Fin m ↦ μ₂ j.succ)) := inferInstance
    let ih := measurePreserving_piZip_fin m (fun j ↦ α j.succ) (fun j ↦ β j.succ)
      (fun j ↦ μ₁ j.succ) (fun j ↦ μ₂ j.succ)
    let e12 := (MeasurableEquiv.piFinSuccAbove (fun i ↦ α i × β i) 0).symm
    have hmp12 : MeasurePreserving e12
        (((μ₁ 0).prod (μ₂ 0)).prod (Measure.pi fun j : Fin m ↦ (μ₁ j.succ).prod (μ₂ j.succ)))
        (Measure.pi fun i ↦ (μ₁ i).prod (μ₂ i)) :=
      (measurePreserving_piFinSuccAbove (fun i ↦ (μ₁ i).prod (μ₂ i)) 0).symm
    let μA := μ₁ 0
    let μB := Measure.pi fun j : Fin m ↦ μ₁ j.succ
    let μC := μ₂ 0
    let μD := Measure.pi fun j : Fin m ↦ μ₂ j.succ
    let swapMid : (α 0 × (∀ j : Fin m, α j.succ)) × (β 0 × (∀ j : Fin m, β j.succ)) →
        (α 0 × β 0) × ((∀ j : Fin m, α j.succ) × (∀ j : Fin m, β j.succ)) :=
      fun ⟨⟨a0, a'⟩, ⟨b0, b'⟩⟩ ↦ ((a0, b0), (a', b'))
    have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
    have h2 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB μC μD).symm
    have h3 := (MeasurePreserving.id μA).prod
      ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
    have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
    have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
    have hmp_swap : MeasurePreserving swapMid
        ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) :=
      (h5.comp (h4.comp (h3.comp (h2.comp h1)))).congr (by fun_prop)
        (ae_of_all _ fun ⟨⟨a0, a'⟩, ⟨b0, b'⟩⟩ ↦ rfl)
    have hmp_mid := (MeasurePreserving.id ((μ₁ 0).prod (μ₂ 0))).prod ih
    have hmp_inv := (measurePreserving_piFinSuccAbove μ₁ 0).prod
      (measurePreserving_piFinSuccAbove μ₂ 0)
    have htot := hmp12.comp ((hmp_mid.comp hmp_swap).comp hmp_inv)
    have hm_target : Measurable (fun q : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (q.1 i, q.2 i)) :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    refine htot.congr hm_target (ae_of_all _ fun ⟨f, g⟩ ↦ ?_)
    ext i
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private lemma prod_cast_pair_fst {ι : Type*} {α β : ι → Type*} {i j : ι}
    (h : j = i) (a : α j) (b : β j) :
    (cast (congrArg (fun k ↦ α k × β k) h) (a, b)).1 = cast (congrArg α h) a := by
  subst h; rfl

private lemma prod_cast_pair_snd {ι : Type*} {α β : ι → Type*} {i j : ι}
    (h : j = i) (a : α j) (b : β j) :
    (cast (congrArg (fun k ↦ α k × β k) h) (a, b)).2 = cast (congrArg β h) b := by
  subst h; rfl

private lemma cast_apply_eq {ι : Type*} {α : ι → Type*} (f : ∀ i, α i) {i j : ι}
    (h : j = i) : cast (congrArg α h) (f j) = f i := by
  subst h; rfl

private lemma measurePreserving_piZip {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ₁ : ∀ i, Measure (α i)) (μ₂ : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ₁ i)] [∀ i, IsProbabilityMeasure (μ₂ i)] :
    MeasurePreserving (fun q : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (q.1 i, q.2 i))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) (Measure.pi fun i ↦ (μ₁ i).prod (μ₂ i)) := by
  let e := Fintype.equivFin ι
  have hmp1 := (measurePreserving_piCongrLeft μ₁ e.symm).symm
  have hmp2 := (measurePreserving_piCongrLeft μ₂ e.symm).symm
  have hmp_fin := measurePreserving_piZip_fin (Fintype.card ι)
    (fun j ↦ α (e.symm j)) (fun j ↦ β (e.symm j))
    (fun j ↦ μ₁ (e.symm j)) (fun j ↦ μ₂ (e.symm j))
  have hmp_out := measurePreserving_piCongrLeft (fun i ↦ (μ₁ i).prod (μ₂ i)) e.symm
  have htot := hmp_out.comp (hmp_fin.comp (hmp1.prod hmp2))
  have hm_target : Measurable (fun q : (∀ i, α i) × (∀ i, β i) ↦ fun i ↦ (q.1 i, q.2 i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine htot.congr hm_target (ae_of_all _ fun ⟨f, g⟩ ↦ ?_)
  ext i
  · change ((Equiv.piCongrLeft (fun i ↦ α i × β i) e.symm)
        (fun j ↦ (f (e.symm j), g (e.symm j))) i).1 = f i
    rw [Equiv.piCongrLeft_apply_eq_cast, prod_cast_pair_fst (by simp)]
    exact cast_apply_eq f (by simp)
  · change ((Equiv.piCongrLeft (fun i ↦ α i × β i) e.symm)
        (fun j ↦ (f (e.symm j), g (e.symm j))) i).2 = g i
    rw [Equiv.piCongrLeft_apply_eq_cast, prod_cast_pair_snd (by simp)]
    exact cast_apply_eq g (by simp)

/-- Joint initialization and pruning data across hidden neurons `(l, i) : Fin L × Fin r_n`
follows the product measure `Measure.pi (fun p ↦ nodeDataLaw d r_n r p.1.val A B)`. -/
theorem nodeDataOf_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d L r_n r : ℕ} {A B : ℝ} (hL : 1 ≤ L) (hr : r ≤ r_n) (hA : 0 < A) (hB : 0 < B)
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    (hw0 : IsUniformWeightInit μ A B w0) (hm : IsUniformPruneLaw μ r mask)
    (hind : IndepFun w0 mask μ) :
    μ.map (fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) =
      Measure.pi fun p : Fin L × Fin r_n ↦ nodeDataLaw d r_n r p.1.val A B := by
  have := hw0.2.2.1.isProbabilityMeasure
  have := isProbabilityMeasure_uniformIccMeasure hA
  have := isProbabilityMeasure_uniformIccMeasure hB
  have := isProbabilityMeasure_uniformSubsetMeasure hr
  have := fun p : Fin L × Fin r_n ↦
    isProbabilityMeasure_nodeWeightLaw (d := d) (r_n := r_n) (l := p.1.val) hA hB
  have := fun p : Fin L × Fin r_n ↦
    isProbabilityMeasure_maskPadLaw (r_n := r_n) (r := r) (l := p.1.val) hr
  have := fun p : Fin L × Fin r_n ↦
    isProbabilityMeasure_nodeDataLaw (d := d) (r_n := r_n) (r := r) (l := p.1.val) hr hA hB
  have hm_w : Measurable (fun ω p ↦ blockWOf (d := d) (L := L) (r_n := r_n) p (w0 ω)) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_blockWOf p).comp hw0.1
  have hm_m : Measurable (fun ω p ↦ maskPadOf (L := L) (r_n := r_n) p (mask ω)) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_maskPadOf p).comp hm.1
  have hind_pm : IndepFun
      (fun ω p ↦ blockWOf (d := d) (L := L) (r_n := r_n) p (w0 ω))
      (fun ω p ↦ maskPadOf (L := L) (r_n := r_n) p (mask ω)) μ :=
    hind.comp
      (measurable_pi_iff.mpr fun p ↦ measurable_blockWOf p)
      (measurable_pi_iff.mpr fun p ↦ measurable_maskPadOf p)
  have hprod_eq :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_w.aemeasurable hm_m.aemeasurable).mp hind_pm
  rw [nodeDataOf_weight_law hA hB hw0, nodeDataOf_mask_law hL hr hm] at hprod_eq
  let νW := fun p : Fin L × Fin r_n ↦ nodeWeightLaw d r_n p.1.val A B
  let νM := fun p : Fin L × Fin r_n ↦ maskPadLaw r_n r p.1.val
  have hmp_zip := measurePreserving_piZip νW νM
  have hmp_comb : MeasurePreserving
      (fun (y : (p : Fin L × Fin r_n) → NodeWeightType d r_n p.1.val × Finset (Fin r_n)) p ↦
        combineWeightMask p (y p))
      (Measure.pi fun p ↦ (νW p).prod (νM p))
      (Measure.pi fun p ↦ nodeDataLaw d r_n r p.1.val A B) := by
    refine measurePreserving_pi _ _ fun p ↦ ?_
    refine ⟨measurable_combineWeightMask p, ?_⟩
    by_cases hp : p.1.val = 0
    · have hcW : νW p = Measure.map (castNodeWeightZero hp)
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) :=
        nodeWeightLaw_zero_eq hp
      have hcM : νM p = Measure.dirac ∅ := maskPadLaw_zero_eq hp
      have hcD : nodeDataLaw d r_n r p.1.val A B = Measure.map (castNodeDataZero hp)
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) :=
        nodeDataLaw_zero_eq hp
      have hsf_w : IsProbabilityMeasure (Measure.map (castNodeWeightZero (d := d) (r_n := r_n) hp)
          ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A))) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_castNodeWeightZero hp).aemeasurable).mpr inferInstance
      rw [hcW, hcM, hcD, Measure.prod_dirac]
      have hpad : Measure.map (fun x : NodeWeightType d r_n p.1.val ↦
            (x, (∅ : Finset (Fin r_n))))
          (Measure.map (castNodeWeightZero (d := d) (r_n := r_n) hp)
            ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A))) =
          Measure.map (fun a : (Fin d → ℝ) × ℝ ↦
            (castNodeWeightZero (d := d) (r_n := r_n) hp a, (∅ : Finset (Fin r_n))))
            ((Measure.pi fun _ : Fin d ↦ uniformIccMeasure A).prod (uniformIccMeasure A)) :=
        Measure.map_map (measurable_id.prodMk measurable_const)
          (measurable_castNodeWeightZero hp)
      rw [hpad, Measure.map_map (measurable_combineWeightMask p)
          ((measurable_castNodeWeightZero hp).prodMk measurable_const)]
      congr 1
      ext ⟨w, b⟩
      dsimp [Function.comp_apply, combineWeightMask]
      simp only [hp, ↓reduceDIte]
      exact castNodeDataZero_uncast hp hp (w, b)
    · have hl_succ : p.1.val = (p.1.val - 1) + 1 := by omega
      have hcW : νW p = Measure.map (castNodeWeightSucc hl_succ)
          ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B)) :=
        nodeWeightLaw_succ_eq hl_succ
      have hcM : νM p = uniformSubsetMeasure r_n r := maskPadLaw_succ_eq hl_succ
      have hcD : nodeDataLaw d r_n r p.1.val A B = Measure.map (castNodeDataSucc hl_succ)
          ((uniformSubsetMeasure r_n r).prod
            ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))) :=
        nodeDataLaw_succ_eq hl_succ
      rw [hcW, hcM, hcD]
      have hcomm : ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod
            (uniformIccMeasure B)).prod (uniformSubsetMeasure r_n r) =
          Measure.map Prod.swap
            ((uniformSubsetMeasure r_n r).prod
              ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod
                (uniformIccMeasure B))) :=
        (Measure.prod_swap).symm
      have hprod_map : (Measure.map (castNodeWeightSucc (d := d) (r_n := r_n) hl_succ)
            ((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod
              (uniformIccMeasure B))).prod (uniformSubsetMeasure r_n r) =
          Measure.map (Prod.map (castNodeWeightSucc (d := d) (r_n := r_n) hl_succ) id)
            (((Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod
              (uniformIccMeasure B)).prod (uniformSubsetMeasure r_n r)) := by
        have h1 := Measure.map_prod_map
          (μa := (Measure.pi fun _ : Fin r_n ↦ uniformIccMeasure B).prod (uniformIccMeasure B))
          (μc := uniformSubsetMeasure r_n r)
          (f := castNodeWeightSucc (d := d) (r_n := r_n) hl_succ) (g := id)
          (measurable_castNodeWeightSucc (d := d) (r_n := r_n) hl_succ) measurable_id
        rw [Measure.map_id] at h1
        exact h1
      rw [hprod_map, hcomm, Measure.map_map (measurable_combineWeightMask p)
          ((measurable_castNodeWeightSucc hl_succ).prodMap measurable_id),
        Measure.map_map ((measurable_combineWeightMask p).comp
          ((measurable_castNodeWeightSucc hl_succ).prodMap measurable_id)) measurable_swap]
      congr 1
      ext ⟨m, wb⟩
      dsimp [Function.comp_apply, Prod.map, Prod.swap, combineWeightMask]
      simp only [hp, ↓reduceDIte]
      exact castNodeDataSucc_uncast _ hl_succ m wb
  have hmp_tot := hmp_comb.comp hmp_zip
  have hfun_eq : (fun ω p ↦ nodeDataOf (w0 ω) (mask ω) p) =
      (fun y p ↦ combineWeightMask p (y p)) ∘
        (fun q : ((p : Fin L × Fin r_n) → NodeWeightType d r_n p.1.val) ×
            ((p : Fin L × Fin r_n) → Finset (Fin r_n)) ↦ fun p ↦ (q.1 p, q.2 p)) ∘
        (fun ω ↦ (fun p ↦ blockWOf p (w0 ω), fun p ↦ maskPadOf p (mask ω))) := by
    ext ω p
    dsimp [Function.comp_apply, combineWeightMask, nodeDataOf, blockWOf, maskPadOf]
    by_cases hl : p.1.val = 0
    · simp only [hl, ↓reduceDIte]
      exact (castNodeDataZero_uncast hl hl _).symm
    · simp only [hl, ↓reduceDIte]
      exact (castNodeDataSucc_uncast _ _ _ _).symm
  have hm_pair : Measurable (fun ω ↦ (fun p ↦ blockWOf p (w0 ω), fun p ↦ maskPadOf p (mask ω))) :=
    hm_w.prodMk hm_m
  rw [hfun_eq]
  calc Measure.map
        (((fun y p ↦ combineWeightMask p (y p)) ∘
          (fun q : ((p : Fin L × Fin r_n) → NodeWeightType d r_n p.1.val) ×
              ((p : Fin L × Fin r_n) → Finset (Fin r_n)) ↦ fun p ↦ (q.1 p, q.2 p))) ∘
          (fun ω ↦ (fun p ↦ blockWOf p (w0 ω), fun p ↦ maskPadOf p (mask ω)))) μ
      = Measure.map
          ((fun y p ↦ combineWeightMask p (y p)) ∘
            (fun q : ((p : Fin L × Fin r_n) → NodeWeightType d r_n p.1.val) ×
                ((p : Fin L × Fin r_n) → Finset (Fin r_n)) ↦ fun p ↦ (q.1 p, q.2 p)))
          (Measure.map (fun ω ↦ (fun p ↦ blockWOf p (w0 ω), fun p ↦ maskPadOf p (mask ω))) μ) :=
        (Measure.map_map hmp_tot.measurable hm_pair).symm
    _ = Measure.map
          ((fun y p ↦ combineWeightMask p (y p)) ∘
            (fun q : ((p : Fin L × Fin r_n) → NodeWeightType d r_n p.1.val) ×
                ((p : Fin L × Fin r_n) → Finset (Fin r_n)) ↦ fun p ↦ (q.1 p, q.2 p)))
          ((Measure.pi νW).prod (Measure.pi νM)) := by
        rw [hprod_eq]
    _ = Measure.pi fun p ↦ nodeDataLaw d r_n r p.1.val A B := hmp_tot.map_eq

end NodeDataLaw

end Papers.arxiv_2608_25743
