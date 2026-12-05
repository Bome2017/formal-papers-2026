module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769, https://arxiv.org/abs/2606.06769v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.Basic
public import Papers.arxiv_2606_06769.StoppedSuprema

/-!
# Finite-Tree Stopping Masks and Upper Semi-Analyticity of the Continuation Envelope

This module defines finite-tree stopping masks `FinTreeMask` (`ℳ_T`), the induced mask
parameterization `inducedMask` (`M_{τ, θ}`) with its surjectivity `inducedMask_surjective`
(`lemma:surj`), and the mask evaluation functional `maskEval` (`h_M`), and proves that the
continuation envelope `u(x^t) = sup_{Q ∈ ℋ_{Φ, S}^∞} sup_{τ ∈ 𝒯_*} E_Q[f^{x^t}_τ]` is upper
semi-analytic whenever `S` is Borel convex (`prop:continuation-envelope-usa`).

## Main declarations

- `Papers.arxiv_2606_06769.FinTreeMask`, `Papers.arxiv_2606_06769.FinTreeMask.internal`,
  `Papers.arxiv_2606_06769.FinTreeMask.leaves`: stopping masks on the full `d`-ary tree of depth
  `T`.
- `Papers.arxiv_2606_06769.inducedMask`, `Papers.arxiv_2606_06769.inducedMask_surjective`:
  induced mask `M_{τ, θ}` and surjectivity of `(τ, θ) ↦ (M_{τ, θ}, θ)` (`lemma:surj`).
- `Papers.arxiv_2606_06769.maskEval`, `Papers.arxiv_2606_06769.maskEval_inducedMask_eq`,
  `Papers.arxiv_2606_06769.upperSemianalytic_continuationEnvelope`: mask evaluation identity and
  upper semi-analyticity of the continuation envelope (`prop:continuation-envelope-usa`).

## Source correspondence

Read against `main.tex` (`arXiv:2606.06769v2`):
- Appendix F.3 (`Masks`): `FinTreeMask`, `inducedMask`, `inducedMask_surjective` (`lemma:surj`).
- Appendix F.4 (`Semi-analyticity`): `maskEval`, `maskEval_inducedMask_eq`,
  `upperSemianalytic_continuationEnvelope` (`prop:continuation-envelope-usa`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2606_06769

/-! ### Ancestor Restrictions and Finite-Tree Stopping Masks (`ℳ_T`) -/

section TreeMasks

variable {X : Type*} {d T : ℕ}

/-- Ancestor node at depth `s ≤ |v|` along the path from the root to `v : FinTreeNode d T`. -/
def finTreeRestrictNode (v : FinTreeNode d T) {s : ℕ} (hs : s ≤ v.1.1) : FinTreeNode d T :=
  ⟨⟨s, lt_of_le_of_lt hs v.1.isLt⟩, fun k ↦ v.2 ⟨k.1, lt_of_lt_of_le k.isLt hs⟩⟩

theorem finTreeRestrictNode_def (v : FinTreeNode d T) {s : ℕ} (hs : s ≤ v.1.1) :
    finTreeRestrictNode v hs =
      ⟨⟨s, lt_of_le_of_lt hs v.1.isLt⟩, fun k ↦ v.2 ⟨k.1, lt_of_lt_of_le k.isLt hs⟩⟩ := by rfl

@[simp] theorem finTreeRestrictNode_fst (v : FinTreeNode d T) {s : ℕ} (hs : s ≤ v.1.1) :
    (finTreeRestrictNode v hs).1.1 = s := by rfl

private lemma finTreeTrace_restrictNode_eq (θ : FinTreeNonRoot d T → X × ℝ)
    (v : FinTreeNode d T) {s : ℕ} (hs : s ≤ v.1.1) {k : ℕ}
    (hk1 : k < (finTreeRestrictNode v hs).1.1) (hk2 : k < v.1.1) :
    finTreeTrace θ (finTreeRestrictNode v hs) ⟨k, hk1⟩ = finTreeTrace θ v ⟨k, hk2⟩ := by
  simp only [finTreeTrace_apply, finTreePrefixNonRoot_def]
  rfl

private lemma finTreeTrace_finTreeChildNode_castSucc (θ : FinTreeNonRoot d T → X × ℝ)
    {u : FinTreeNode d T} (hu : u.1.1 < T) (j : Fin d) {k : ℕ} (hk : k < u.1.1)
    (hk' : k < (finTreeChildNode u j).1.1) :
    finTreeTrace θ (finTreeChildNode u j) ⟨k, hk'⟩ = finTreeTrace θ u ⟨k, hk⟩ := by
  have h := finTreeTrace_finTreeChildNode θ hu j (Fin.castSucc ⟨k, hk⟩)
  simp only [Fin.snoc_castSucc] at h
  rw [← h]
  exact congrArg (finTreeTrace θ (finTreeChildNode u j)) (Fin.ext rfl)

private lemma eq_childNode_restrictNode {v : FinTreeNode d T} (hv : 0 < v.1.1) :
    v = finTreeChildNode (finTreeRestrictNode v (Nat.sub_le v.1.1 1))
      (v.2 ⟨v.1.1 - 1, Nat.sub_lt hv Nat.one_pos⟩) := by
  rcases v with ⟨⟨s, hs⟩, p⟩; dsimp only at hv
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hs'_lt : s' < T := Nat.lt_of_succ_lt_succ hs
  let pa := finTreeRestrictNode ⟨⟨s' + 1, hs⟩, p⟩ (Nat.sub_le (s' + 1) 1)
  have hpa_eq : pa = ⟨⟨s', Nat.lt_of_succ_lt hs⟩, fun k ↦ p ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩⟩ :=
    rfl
  change ⟨⟨s' + 1, hs⟩, p⟩ = finTreeChildNode pa _
  rw [finTreeChildNode_of_lt (by rw [hpa_eq]; exact hs'_lt)]
  refine Sigma.ext (Fin.ext (by simp [hpa_eq])) ?_
  rw [Fin.heq_fun_iff (by simp [hpa_eq])]
  intro i
  change p i = (@Fin.snoc pa.1.1 (fun _ ↦ Fin d) pa.2 _) ⟨i.1, by simp [hpa_eq, i.isLt]⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · have hl : (⟨(Fin.last s').1, by simp [hpa_eq]⟩ : Fin (pa.1.1 + 1)) = Fin.last pa.1.1 :=
      Fin.ext (by simp [hpa_eq])
    rw [hl, Fin.snoc_last]
    rfl
  · have hc : (⟨k.castSucc.1, by simp [hpa_eq]⟩ : Fin (pa.1.1 + 1)) =
        (⟨k.1, by simp [hpa_eq]⟩ : Fin pa.1.1).castSucc :=
      Fin.ext rfl
    rw [hc, Fin.snoc_castSucc]
    rfl

/-- A stopping mask `M` on the full `d`-ary tree of depth `T` (`ℳ_T`). -/
@[ext]
structure FinTreeMask (d T : ℕ) where
  /-- Subset of tree nodes belonging to the mask. -/
  nodes : Finset (FinTreeNode d T)
  /-- Condition (i): the root node belongs to the mask. -/
  root_mem : finTreeRoot d T ∈ nodes
  /-- Condition (ii): ancestor closure along paths from the root. -/
  ancestor_mem : ∀ {v : FinTreeNode d T}, v ∈ nodes →
    ∀ {s : ℕ} (hs : s ≤ v.1.1), finTreeRestrictNode v hs ∈ nodes
  /-- Condition (iii): all-or-none branching at every mask node strictly above depth `T`. -/
  children_all_or_none : ∀ {v : FinTreeNode d T}, v ∈ nodes → v.1.1 < T →
    (∀ j : Fin d, finTreeChildNode v j ∈ nodes) ∨
      (∀ j : Fin d, finTreeChildNode v j ∉ nodes)

instance instFiniteFinTreeMask {d T : ℕ} : Finite (FinTreeMask d T) :=
  Finite.of_injective FinTreeMask.nodes fun _ _ h ↦ FinTreeMask.ext h

instance instNonemptyFinTreeMask {d T : ℕ} : Nonempty (FinTreeMask d T) :=
  ⟨{ nodes := {finTreeRoot d T}
     root_mem := Finset.mem_singleton_self _
     ancestor_mem := fun {v} hv {s} hs ↦ by
       obtain rfl := Finset.mem_singleton.mp hv
       obtain rfl : s = 0 := Nat.le_zero.mp hs
       refine Finset.mem_singleton.mpr (Sigma.ext (Fin.ext rfl) ?_)
       rw [Fin.heq_fun_iff (by simp)]; intro i; exact absurd i.isLt (by simp)
     children_all_or_none := fun {v} hv hlt ↦ by
       obtain rfl := Finset.mem_singleton.mp hv
       exact Or.inr fun j hmem ↦ by
         have hfst := congrArg (fun u : FinTreeNode d T ↦ u.1.1) (Finset.mem_singleton.mp hmem)
         rw [finTreeChildNode_fst_of_lt hlt] at hfst
         exact absurd hfst (Nat.succ_ne_zero _) }⟩

/-- Internal nodes `ℐ_M` of a stopping mask `M`: mask nodes `v` with `|v| < T` having at least one
child in `M`. -/
def FinTreeMask.internal {d T : ℕ} (M : FinTreeMask d T) : Finset (FinTreeNode d T) := by
  classical
  exact M.nodes.filter fun v ↦ v.1.1 < T ∧ ∃ j : Fin d, finTreeChildNode v j ∈ M.nodes

/-- Leaf nodes `ℒ_M = M \ ℐ_M` of a stopping mask `M`. -/
def FinTreeMask.leaves {d T : ℕ} (M : FinTreeMask d T) : Finset (FinTreeNode d T) := by
  classical
  exact M.nodes \ M.internal

theorem FinTreeMask.mem_internal_iff {d T : ℕ} {M : FinTreeMask d T} {v : FinTreeNode d T} :
    v ∈ M.internal ↔ v ∈ M.nodes ∧ v.1.1 < T ∧ ∃ j : Fin d, finTreeChildNode v j ∈ M.nodes := by
  classical
  simp [FinTreeMask.internal]

theorem FinTreeMask.mem_leaves_iff {d T : ℕ} {M : FinTreeMask d T} {v : FinTreeNode d T} :
    v ∈ M.leaves ↔
      v ∈ M.nodes ∧ (v.1.1 = T ∨ ∀ j : Fin d, finTreeChildNode v j ∉ M.nodes) := by
  classical
  simp only [FinTreeMask.leaves, Finset.mem_sdiff, FinTreeMask.mem_internal_iff]
  refine ⟨fun ⟨hv, hnot⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hdisj⟩ ↦ ⟨hv, fun ⟨_, hlt, hch⟩ ↦ ?_⟩⟩
  · by_cases hlt : v.1.1 < T
    · exact Or.inr fun j hj ↦ hnot ⟨hv, hlt, j, hj⟩
    · exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ v.1.isLt) (le_of_not_gt hlt))
  · rcases hdisj with heq | hno
    · rw [heq] at hlt; exact absurd hlt (lt_irrefl T)
    · obtain ⟨j, hj⟩ := hch; exact hno j hj

theorem FinTreeMask.child_mem_of_mem_internal {d T : ℕ} {M : FinTreeMask d T}
    {v : FinTreeNode d T} (hv : v ∈ M.internal) (j : Fin d) :
    finTreeChildNode v j ∈ M.nodes := by
  obtain ⟨hv_mem, hlt, j₀, hj₀⟩ := M.mem_internal_iff.mp hv
  rcases M.children_all_or_none hv_mem hlt with hall | hnone
  · exact hall j
  · exact absurd hj₀ (hnone j₀)

end TreeMasks

/-! ### Induced Masks and Surjectivity (`lemma:surj`) -/

section InducedMasks

variable {X : Type*} [MeasurableSpace X] {d T m : ℕ}

private abbrev nodeReachable (τ : (ℕ → X) → WithTop ℕ) (θ : FinTreeNonRoot d T → X × ℝ)
    (v : FinTreeNode d T) : Prop :=
  ∀ s (hs : s < v.1.1), ∃ ω : ℕ → X,
    (∀ i : Fin s, ω i.1 = finTreeTrace θ v ⟨i.1, lt_trans i.isLt hs⟩) ∧
      (s : WithTop ℕ) < τ ω

/-- Stopping mask `M_{τ, θ}` induced on the `d`-ary tree of depth `T` by a stopping time `τ` and
tree parameterization `θ`. -/
noncomputable def inducedMask (τ : (ℕ → X) → WithTop ℕ)
    (_hτ : IsStoppingTime (seqFiltration X) τ)
    (θ : FinTreeNonRoot d T → X × ℝ) : FinTreeMask d T := by
  classical
  refine
    { nodes := Finset.univ.filter fun v ↦ nodeReachable τ θ v
      root_mem := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun s hs ↦ absurd hs (Nat.not_lt_zero s)⟩
      ancestor_mem := fun {v} hv {s'} hs' ↦ ?_
      children_all_or_none := fun {v} hv hlt ↦ ?_ }
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩
    have hr' : r < s' := by simpa using hr
    obtain ⟨ω, hω_tr, hω_lt⟩ := (Finset.mem_filter.mp hv).2 r (lt_of_lt_of_le hr' hs')
    exact ⟨ω, fun i ↦ (hω_tr i).trans
      (finTreeTrace_restrictNode_eq θ v hs' (lt_trans i.isLt hr)
        (lt_trans i.isLt (lt_of_lt_of_le hr' hs'))).symm, hω_lt⟩
  · have hv_reach := (Finset.mem_filter.mp hv).2
    by_cases hstep : ∃ ω₀ : ℕ → X, (∀ i : Fin v.1.1, ω₀ i.1 = finTreeTrace θ v i) ∧
        (v.1.1 : WithTop ℕ) < τ ω₀
    · refine Or.inl fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩
      have hr' : r < v.1.1 + 1 := by simpa [finTreeChildNode_fst_of_lt hlt] using hr
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hr_lt | rfl
      · obtain ⟨ω, hω_tr, hω_lt⟩ := hv_reach r hr_lt
        exact ⟨ω, fun i ↦ (hω_tr i).trans
          (finTreeTrace_finTreeChildNode_castSucc θ hlt j (lt_trans i.isLt hr_lt)
            (lt_trans i.isLt hr)).symm, hω_lt⟩
      · obtain ⟨ω₀, hω₀_tr, hω₀_lt⟩ := hstep
        exact ⟨ω₀, fun i ↦ (hω₀_tr i).trans
          (finTreeTrace_finTreeChildNode_castSucc θ hlt j i.isLt
            (lt_trans i.isLt hr)).symm, hω₀_lt⟩
    · refine Or.inr fun j hmem ↦ hstep ?_
      have hlt_ch : v.1.1 < (finTreeChildNode v j).1.1 := by
        rw [finTreeChildNode_fst_of_lt hlt]; exact Nat.lt_succ_self _
      obtain ⟨ω, hω_tr, hω_lt⟩ := (Finset.mem_filter.mp hmem).2 v.1.1 hlt_ch
      exact ⟨ω, fun i ↦ (hω_tr i).trans
        (finTreeTrace_finTreeChildNode_castSucc θ hlt j i.isLt (lt_trans i.isLt hlt_ch)), hω_lt⟩

theorem mem_inducedMask_iff {τ : (ℕ → X) → WithTop ℕ} {hτ : IsStoppingTime (seqFiltration X) τ}
    {θ : FinTreeNonRoot d T → X × ℝ} {v : FinTreeNode d T} :
    v ∈ (inducedMask τ hτ θ).nodes ↔
      ∀ s (hs : s < v.1.1), ∃ ω : ℕ → X,
        (∀ i : Fin s, ω i.1 = finTreeTrace θ v ⟨i.1, lt_trans i.isLt hs⟩) ∧
          (s : WithTop ℕ) < τ ω := by
  classical
  simp only [inducedMask, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Surjectivity of `(τ, θ) ↦ (M_{τ, θ}, θ)` onto `ℳ_{T + 1} × Θ_{T + 1}` (`lemma:surj`). -/
theorem inducedMask_surjective [MeasurableSingletonClass X] {Phi : X → Fin m → ℝ}
    {S : Set (Fin m → ℝ)} (T : ℕ) (M : FinTreeMask (coarseDim Phi S) (T + 1))
    {θ : FinTreeNonRoot (coarseDim Phi S) (T + 1) → X × ℝ}
    (hθ : θ ∈ finTreeParamSet Phi S (T + 1)) :
    ∃ (τ : (ℕ → X) → WithTop ℕ) (hτ : IsStoppingTime (seqFiltration X) τ),
      (∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ)) ∧ inducedMask τ hτ θ = M := by
  classical
  let d := coarseDim Phi S
  let C : (t : ℕ) → Set (Fin t → X) := fun t ↦
    {y | ∃ v ∈ M.internal, ∃ hv : v.1.1 = t,
      y = fun i : Fin t ↦ finTreeTrace θ v ⟨i.1, hv ▸ i.isLt⟩}
  have hC_empty : C (T + 1) = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, C]
    rintro ⟨v, hv, heq, -⟩
    exact absurd heq (M.mem_internal_iff.mp hv).2.1.ne
  have hC_meas : ∀ t, MeasurableSet (C t) := fun t ↦ by
    have hfin : (C t).Finite := by
      by_cases hX : Nonempty X
      · have : Nonempty X := hX
        let f : FinTreeNode d (T + 1) → Fin t → X := fun v i ↦
          if h : i.1 < v.1.1 then finTreeTrace θ v ⟨i.1, h⟩ else Classical.arbitrary X
        refine (M.internal.finite_toSet.image f).subset ?_
        rintro y ⟨v, hv, hvt, hy⟩
        refine ⟨v, hv, funext fun i ↦ ?_⟩
        have hlt : i.1 < v.1.1 := hvt ▸ i.isLt
        rw [hy]
        simp only [f, hlt, ↓reduceDIte]
      · by_cases ht : t = 0
        · subst ht; exact Set.toFinite _
        · have hemp : C t = ∅ := by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, C]
            rintro ⟨v, _, hvt, -⟩
            exact hX ⟨finTreeTrace θ v ⟨0, hvt ▸ Nat.pos_of_ne_zero ht⟩⟩
          rw [hemp]; exact Set.finite_empty
    exact hfin.measurableSet
  have hex : ∀ ω : ℕ → X, ∃ t : ℕ, seqPrefix t ω ∉ C t := fun ω ↦
    ⟨T + 1, by rw [hC_empty]; exact Set.notMem_empty _⟩
  let τ : (ℕ → X) → WithTop ℕ := fun ω ↦ ((Nat.find (hex ω) : ℕ) : WithTop ℕ)
  have hτ_le (ω : ℕ → X) : τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (Nat.find_le (hC_empty ▸ Set.notMem_empty _))
  have hτ_stop : IsStoppingTime (seqFiltration X) τ := fun t ↦ by
    have hle_iff (ω : ℕ → X) : τ ω ≤ WithTop.some t ↔ Nat.find (hex ω) ≤ t := by
      simp [τ]
    have hpre : {ω : ℕ → X | τ ω ≤ WithTop.some t} =
        ⋃ s : Fin (t + 1), (seqPrefix s.1) ⁻¹' (C s.1)ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, hle_iff, Nat.find_le_iff,
        Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun ⟨s, hs, hns⟩ ↦ ⟨⟨s, Nat.lt_succ_of_le hs⟩, hns⟩,
        fun ⟨s, hns⟩ ↦ ⟨s.1, Nat.lt_succ_iff.mp s.isLt, hns⟩⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun s ↦ (seqFiltration X).mono (Nat.lt_succ_iff.mp s.isLt) _ ?_
    rw [seqFiltration_apply]; exact ⟨(C s.1)ᶜ, (hC_meas s.1).compl, rfl⟩
  refine ⟨τ, hτ_stop, hτ_le, ?_⟩
  ext v; simp only [mem_inducedMask_iff]
  constructor
  · intro hv_reach
    suffices h : ∀ (k : ℕ) (u : FinTreeNode d (T + 1)),
        u.1.1 = k → nodeReachable τ θ u → u ∈ M.nodes
      from h v.1.1 v rfl hv_reach
    intro k
    induction k with
    | zero =>
      intro u hu _
      have hu_eq : u = finTreeRoot d (T + 1) := by
        refine Sigma.ext (Fin.ext hu) ?_
        rw [Fin.heq_fun_iff (by simp [hu])]
        intro i; exfalso; have := i.isLt; omega
      exact hu_eq ▸ M.root_mem
    | succ k ih =>
      intro u hu hu_reach
      have hu_pos : 0 < u.1.1 := hu ▸ Nat.succ_pos k
      let pa := finTreeRestrictNode u (Nat.sub_le u.1.1 1)
      have hpa_fst : pa.1.1 = k := by simp [pa, hu]
      have hpa_reach : nodeReachable τ θ pa := fun r hr ↦ by
        have hr' : r < k := by simpa [hpa_fst] using hr
        obtain ⟨ω, hω_tr, hω_lt⟩ := hu_reach r (by rw [hu]; exact Nat.lt_succ_of_lt hr')
        exact ⟨ω, fun i ↦ (hω_tr i).trans
          (finTreeTrace_restrictNode_eq θ u (Nat.sub_le u.1.1 1) (lt_trans i.isLt hr)
            (lt_trans i.isLt (by rw [hu]; exact Nat.lt_succ_of_lt hr'))).symm, hω_lt⟩
      have hpa_mem : pa ∈ M.nodes := ih pa hpa_fst hpa_reach
      obtain ⟨ω, hω_tr, hω_lt⟩ := hu_reach k (by rw [hu]; exact Nat.lt_succ_self k)
      have hω_gt : k < Nat.find (hex ω) := by
        simpa [τ] using hω_lt
      have hpre_mem : seqPrefix k ω ∈ C k := not_not.mp (Nat.find_min (hex ω) hω_gt)
      obtain ⟨u', hu'_int, hu'_fst, hu'_eq⟩ := hpre_mem
      have hpa_eq_u' : pa = u' := by
        have hfst_eq : pa.1 = u'.1 := Fin.ext (hpa_fst.trans hu'_fst.symm)
        have hpa_lt : k < T + 2 := by have := u.1.isLt; omega
        let paK : FinTreeNode d (T + 1) :=
          ⟨⟨k, hpa_lt⟩, fun i : Fin k ↦ pa.2 ⟨i.1, by rw [hpa_fst]; exact i.isLt⟩⟩
        let u'K : FinTreeNode d (T + 1) :=
          ⟨⟨k, hpa_lt⟩, fun i : Fin k ↦ u'.2 ⟨i.1, by rw [hu'_fst]; exact i.isLt⟩⟩
        have htr_pa : ∀ i : Fin k, finTreeTrace θ paK i =
            finTreeTrace θ u ⟨i.1, by rw [hu]; exact Nat.lt_succ_of_lt i.isLt⟩ := by
          intro i
          simp only [finTreeTrace_apply, finTreePrefixNonRoot_def, paK, pa]
          exact congrArg (fun q ↦ (θ q).1) (Sigma.ext (Fin.ext rfl) (heq_of_eq rfl))
        have htr_u' : ∀ i : Fin k, finTreeTrace θ u'K i =
            finTreeTrace θ u' ⟨i.1, hu'_fst ▸ i.isLt⟩ := by
          intro i
          simp only [finTreeTrace_apply, finTreePrefixNonRoot_def, u'K]
        have h_tr_eq : finTreeTrace θ paK = finTreeTrace θ u'K := by
          ext i
          rw [htr_pa i, htr_u' i, ← hω_tr i]
          exact (seqPrefix_apply k ω i).symm.trans (congrFun hu'_eq i)
        have hinj := finTreeTrace_injective_of_depth hθ hpa_lt h_tr_eq
        refine Sigma.ext hfst_eq ?_
        rw [Fin.heq_fun_iff (congrArg Fin.val hfst_eq)]
        intro i
        have hfin := congrFun hinj ⟨i.1, hpa_fst ▸ i.isLt⟩
        simpa [paK, u'K] using hfin
      have hpa_int : pa ∈ M.internal := hpa_eq_u'.symm ▸ hu'_int
      rw [eq_childNode_restrictNode hu_pos]
      exact M.child_mem_of_mem_internal hpa_int _
  · intro hv_mem s hs
    have hω_pos : 0 < v.1.1 := lt_of_le_of_lt (Nat.zero_le s) hs
    let ω₀ : ℕ → X :=
      seqPrepend v.1.1 (finTreeTrace θ v) (fun _ ↦ finTreeTrace θ v ⟨0, hω_pos⟩)
    refine ⟨ω₀, fun i ↦ by simp [ω₀, lt_trans i.isLt hs], ?_⟩
    suffices hlt : s < Nat.find (hex ω₀) by simpa [τ] using hlt
    by_contra! hle
    have hnot : seqPrefix (Nat.find (hex ω₀)) ω₀ ∉ C (Nat.find (hex ω₀)) :=
      Nat.find_spec (hex ω₀)
    apply hnot
    let r := Nat.find (hex ω₀)
    have hr_lt : r < v.1.1 := lt_of_le_of_lt hle hs
    let vr := finTreeRestrictNode v hr_lt.le
    have hvr_int : vr ∈ M.internal := by
      have hltT : r < T + 1 := lt_of_lt_of_le hr_lt (Nat.le_of_lt_succ v.1.isLt)
      refine M.mem_internal_iff.mpr ⟨M.ancestor_mem hv_mem hr_lt.le, hltT, v.2 ⟨r, hr_lt⟩, ?_⟩
      have hvr1 := M.ancestor_mem hv_mem (Nat.succ_le_of_lt hr_lt)
      have hvr_eq : finTreeChildNode vr (v.2 ⟨r, hr_lt⟩) =
          finTreeRestrictNode v (Nat.succ_le_of_lt hr_lt) := by
        have hvr_lt : vr.1.1 < T + 1 := by rw [finTreeRestrictNode_fst]; exact hltT
        rw [finTreeChildNode_of_lt hvr_lt]
        refine Sigma.ext (Fin.ext (by simp [vr])) ?_
        rw [Fin.heq_fun_iff (by simp [vr])]
        intro i
        have hvr_snd (j : Fin vr.1.1) : vr.2 j = v.2 ⟨j.1, lt_of_lt_of_le j.isLt hr_lt.le⟩ := rfl
        have hvr1_snd (j : Fin (finTreeRestrictNode v (Nat.succ_le_of_lt hr_lt)).1.1) :
            (finTreeRestrictNode v (Nat.succ_le_of_lt hr_lt)).2 j =
              v.2 ⟨j.1, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt hr_lt)⟩ := rfl
        rw [hvr1_snd]
        dsimp only
        refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · rw [Fin.snoc_last]; rfl
        · rw [Fin.snoc_castSucc, hvr_snd]; rfl
      rwa [hvr_eq]
    refine ⟨vr, hvr_int, rfl, funext fun i ↦ ?_⟩
    simp only [seqPrefix_apply, ω₀, seqPrepend_lt (lt_trans i.isLt hr_lt)]
    exact (finTreeTrace_restrictNode_eq θ v hr_lt.le i.isLt (lt_trans i.isLt hr_lt)).symm

end InducedMasks

/-! ### Mask Evaluation Identity and Envelope Upper Semi-Analyticity
    (`prop:continuation-envelope-usa`) -/

section ContinuationEnvelope

variable {X : Type*} {d T m t : ℕ}

/-- Mask evaluation functional `h_M(θ) = ∑_{v ∈ ℒ_M} π_θ(v) F_{|v|}(ξ_θ(v))` (`h_M`). -/
noncomputable def maskEval (F : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (M : FinTreeMask d T)
    (θ : FinTreeNonRoot d T → X × ℝ) : ℝ≥0∞ :=
  ∑ v ∈ M.leaves, ENNReal.ofReal (finTreePathProb θ v) * F v.1.1 (finTreeTrace θ v)

theorem maskEval_def (F : (s : ℕ) → (Fin s → X) → ℝ≥0∞) (M : FinTreeMask d T)
    (θ : FinTreeNonRoot d T → X × ℝ) :
    maskEval F M θ =
      ∑ v ∈ M.leaves, ENNReal.ofReal (finTreePathProb θ v) * F v.1.1 (finTreeTrace θ v) := by rfl

theorem maskEval_inducedMask_eq [MeasurableSpace X]
    {Phi : X → Fin m → ℝ} {S : Set (Fin m → ℝ)} (hd : 1 ≤ coarseDim Phi S)
    {F : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hF : IsNonnegProcess F)
    {τ : (ℕ → X) → WithTop ℕ} (hτ : IsStoppingTime (seqFiltration X) τ)
    (hb : ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ))
    {θ : FinTreeNonRoot (coarseDim Phi S) (T + 1) → X × ℝ}
    (hθ : θ ∈ finTreeParamSet Phi S (T + 1)) :
    ∫⁻ y, finStoppedEval F τ y ∂(finTreeMeasure Phi S (T + 1) θ) =
      maskEval F (inducedMask τ hτ θ) θ := by
  classical
  let M := inducedMask τ hτ θ
  rw [lintegral_finTreeMeasure Phi S (T + 1) θ (measurable_finStoppedEval hF hτ)]
  let ωOf (w : Fin (T + 1) → Fin (coarseDim Phi S)) : ℕ → X :=
    seqPrepend (T + 1) (finTreeLeafTrace θ w) (fun _ ↦ finTreeLeafTrace θ w 0)
  have hωOf_lt (w : Fin (T + 1) → Fin (coarseDim Phi S)) (r : ℕ) (hr : r < T + 1) :
      ωOf w r = finTreeLeafTrace θ w ⟨r, hr⟩ := seqPrepend_lt hr _ _
  have hτ_top_ne (w : Fin (T + 1) → Fin (coarseDim Phi S)) : τ (ωOf w) ≠ ⊤ := by
    intro htop; exact absurd (htop ▸ hb (ωOf w)) (by simp)
  let sOf (w : Fin (T + 1) → Fin (coarseDim Phi S)) : ℕ := (τ (ωOf w)).untop (hτ_top_ne w)
  have hτ_eq_sOf (w : Fin (T + 1) → Fin (coarseDim Phi S)) :
      τ (ωOf w) = (sOf w : WithTop ℕ) :=
    (WithTop.coe_untop (τ (ωOf w)) (hτ_top_ne w)).symm
  have hsOf_le (w : Fin (T + 1) → Fin (coarseDim Phi S)) : sOf w ≤ T + 1 :=
    WithTop.coe_le_coe.mp (by simpa [hτ_eq_sOf w] using hb (ωOf w))
  let leafOf (w : Fin (T + 1) → Fin (coarseDim Phi S)) :
      FinTreeNode (coarseDim Phi S) (T + 1) :=
    finTreeRestrictNode (finTreeLeafNode w) (hsOf_le w)
  have hleaf_fst (w : Fin (T + 1) → Fin (coarseDim Phi S)) : (leafOf w).1.1 = sOf w :=
    finTreeRestrictNode_fst _ _
  have hleaf_snd (w : Fin (T + 1) → Fin (coarseDim Phi S)) (i : Fin (leafOf w).1.1) :
      (leafOf w).2 i = w ⟨i.1, lt_of_lt_of_le (by simpa [hleaf_fst] using i.isLt) (hsOf_le w)⟩ :=
    rfl
  have hleaf_trace_pt (w : Fin (T + 1) → Fin (coarseDim Phi S)) {k : ℕ}
      (hk : k < (leafOf w).1.1) :
      finTreeTrace θ (leafOf w) ⟨k, hk⟩ = ωOf w k := by
    have hk' : k < T + 1 := lt_of_lt_of_le (by simpa [hleaf_fst] using hk) (hsOf_le w)
    rw [finTreeTrace_restrictNode_eq θ (finTreeLeafNode w) (hsOf_le w) hk hk',
      hωOf_lt w k hk', finTreeTrace_apply, finTreeLeafTrace_apply, finTreePrefixNonRoot_def]
    rfl
  have hleaf_mem (w : Fin (T + 1) → Fin (coarseDim Phi S)) : leafOf w ∈ M.leaves := by
    have hreach : nodeReachable τ θ (leafOf w) := fun r hr ↦ by
      refine ⟨ωOf w, fun i ↦ ?_, ?_⟩
      · rw [hleaf_trace_pt w (lt_trans i.isLt hr)]
      · have hr' : r < sOf w := by simpa [hleaf_fst] using hr
        rw [hτ_eq_sOf w]; exact WithTop.coe_lt_coe.mpr hr'
    refine M.mem_leaves_iff.mpr ⟨mem_inducedMask_iff.mpr hreach, ?_⟩
    by_cases hlt : sOf w < T + 1
    · right; intro j hj
      have hlt' : (leafOf w).1.1 < T + 1 := by simpa [hleaf_fst] using hlt
      have hlt_ch : sOf w < (finTreeChildNode (leafOf w) j).1.1 := by
        rw [finTreeChildNode_fst_of_lt hlt', hleaf_fst]; exact Nat.lt_succ_self _
      obtain ⟨ω', hω'_tr, hω'_lt⟩ := (mem_inducedMask_iff.mp hj) (sOf w) hlt_ch
      have hpre : seqPrefix (sOf w) ω' = seqPrefix (sOf w) (ωOf w) := by
        ext i
        have hi : i.1 < (leafOf w).1.1 := by rw [hleaf_fst]; exact i.isLt
        rw [seqPrefix_apply, hω'_tr i,
          finTreeTrace_finTreeChildNode_castSucc θ hlt' j hi (lt_trans i.isLt hlt_ch),
          hleaf_trace_pt w hi, seqPrefix_apply]
      have hτ_eq := stoppingTime_eq_seqPrefix_eq hτ (hτ_eq_sOf w).le hpre.symm
      rw [hτ_eq_sOf w] at hτ_eq
      exact absurd (hτ_eq.symm ▸ hω'_lt) (lt_irrefl _)
    · left; exact Nat.le_antisymm (hsOf_le w) (le_of_not_gt hlt)
  have hfiber_iff (v : FinTreeNode (coarseDim Phi S) (T + 1)) (hv : v ∈ M.leaves)
      (w : Fin (T + 1) → Fin (coarseDim Phi S)) :
      leafOf w = v ↔ finTake (Nat.le_of_lt_succ v.1.isLt) w = v.2 := by
    constructor
    · rintro rfl; ext i; rw [finTake_apply, hleaf_snd]
    · intro htake
      have hv_reach := mem_inducedMask_iff.mp (M.mem_leaves_iff.mp hv).1
      have htr_v_pt : ∀ {k : ℕ} (hk : k < v.1.1),
          finTreeTrace θ v ⟨k, hk⟩ = ωOf w k := fun {k} hk ↦ by
        have hkT : k < T + 1 := lt_of_lt_of_le hk (Nat.le_of_lt_succ v.1.isLt)
        rw [hωOf_lt w k hkT, finTreeTrace_apply, finTreeLeafTrace_apply, finTreePrefixNonRoot_def]
        refine congrArg (fun u ↦ (θ u).1)
          (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun l ↦ ?_)))
        dsimp only
        rw [← congrFun htake ⟨l.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp l.isLt) hk⟩, finTake_apply]
      have hv_le : v.1.1 ≤ sOf w := by
        by_contra! hs_lt
        obtain ⟨ω', hω'_tr, hω'_lt⟩ := hv_reach (sOf w) hs_lt
        have hpre : seqPrefix (sOf w) ω' = seqPrefix (sOf w) (ωOf w) := by
          ext i; rw [seqPrefix_apply, hω'_tr i, htr_v_pt (lt_trans i.isLt hs_lt), seqPrefix_apply]
        have hτ_eq := stoppingTime_eq_seqPrefix_eq hτ (hτ_eq_sOf w).le hpre.symm
        rw [hτ_eq_sOf w] at hτ_eq
        exact absurd (hτ_eq.symm ▸ hω'_lt) (lt_irrefl _)
      have hs_le : sOf w ≤ v.1.1 := by
        by_contra! hv_lt
        have hv_ltT : v.1.1 < T + 1 := lt_of_lt_of_le hv_lt (hsOf_le w)
        rcases (M.mem_leaves_iff.mp hv).2 with htop | hnone
        · rw [htop] at hv_ltT; exact absurd hv_ltT (lt_irrefl _)
        · apply hnone ⟨0, hd⟩
          have hlt_ch : v.1.1 < (finTreeChildNode v ⟨0, hd⟩).1.1 := by
            rw [finTreeChildNode_fst_of_lt hv_ltT]; exact Nat.lt_succ_self _
          refine mem_inducedMask_iff.mpr fun r hr ↦ ?_
          have hr' : r < v.1.1 + 1 := by simpa [finTreeChildNode_fst_of_lt hv_ltT] using hr
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hr_lt | rfl
          · obtain ⟨ω', hω'_tr, hω'_lt⟩ := hv_reach r hr_lt
            exact ⟨ω', fun i ↦ (hω'_tr i).trans
              (finTreeTrace_finTreeChildNode_castSucc θ hv_ltT ⟨0, hd⟩
                (lt_trans i.isLt hr_lt) (lt_trans i.isLt hr)).symm, hω'_lt⟩
          · refine ⟨ωOf w, fun i ↦ ?_, ?_⟩
            · rw [finTreeTrace_finTreeChildNode_castSucc θ hv_ltT ⟨0, hd⟩ i.isLt
                (lt_trans i.isLt hr), htr_v_pt i.isLt]
            · rw [hτ_eq_sOf w]; exact WithTop.coe_lt_coe.mpr hv_lt
      have hs_eq : (leafOf w).1.1 = v.1.1 := (hleaf_fst w).trans (le_antisymm hs_le hv_le)
      refine Sigma.ext (Fin.ext hs_eq) ?_
      rw [Fin.heq_fun_iff hs_eq]
      intro i
      rw [hleaf_snd]
      rw [← congrFun htake ⟨i.1, hs_eq ▸ i.isLt⟩, finTake_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (fun w _ ↦ hleaf_mem w) (g := leafOf)
    (f := fun w ↦ ENNReal.ofReal (finTreePathProb θ (finTreeLeafNode w)) *
      finStoppedEval F τ (finTreeLeafTrace θ w))]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hterm (w : Fin (T + 1) → Fin (coarseDim Phi S)) (hw : leafOf w = v) :
      finStoppedEval F τ (finTreeLeafTrace θ w) = F v.1.1 (finTreeTrace θ v) := by
    rw [finStoppedEval_apply]
    change evalProcessAt F τ (ωOf w) = _
    rw [evalProcessAt_coe (hτ_eq_sOf w)]
    have htr : seqPrefix (sOf w) (ωOf w) =
        fun i : Fin (sOf w) ↦ finTreeTrace θ (leafOf w) ⟨i.1, by rw [hleaf_fst]; exact i.isLt⟩ := by
      ext i; rw [seqPrefix_apply, hleaf_trace_pt w (by rw [hleaf_fst]; exact i.isLt)]
    rw [htr]; subst hw; rfl
  have hsum_filt :
      (∑ w ∈ Finset.univ.filter (fun w ↦ leafOf w = v),
          ENNReal.ofReal (finTreePathProb θ (finTreeLeafNode w)) *
            finStoppedEval F τ (finTreeLeafTrace θ w)) =
        (∑ w ∈ Finset.univ, ENNReal.ofReal
            (if finTake (Nat.le_of_lt_succ v.1.isLt) w = v.2 then
              finTreePathProb θ (finTreeLeafNode w) else 0)) *
          F v.1.1 (finTreeTrace θ v) := by
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : leafOf w = v
    · have ht := (hfiber_iff v hv w).mp hw
      simp only [hw, ↓reduceIte, ht, hterm w hw]
    · have ht : finTake (Nat.le_of_lt_succ v.1.isLt) w ≠ v.2 :=
        mt (hfiber_iff v hv w).mpr hw
      simp [hw, ht]
  rw [hsum_filt, ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ by
      split_ifs <;> [exact finTreePathProb_nonneg hθ _; exact le_rfl]),
    sum_finTreeLeaf_prefix hθ (T + 1 - v.1.1) v.1.1 (Nat.le_of_lt_succ v.1.isLt) rfl v.2]

private lemma toEReal_iSup_of_nonempty {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞).toEReal) = ⨆ i, (f i).toEReal := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f i))
  refine le_of_forall_lt fun c hc ↦ ?_
  induction c with
  | bot =>
    exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (le_iSup_of_le (Classical.arbitrary ι) (EReal.coe_ennreal_nonneg _))
  | coe γ =>
    rcases lt_or_ge γ 0 with hγ | hγ
    · exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hγ)
        (by simpa using le_iSup_of_le (Classical.arbitrary ι) (EReal.coe_ennreal_nonneg (f _)))
    · have h1 : ((ENNReal.ofReal γ : ℝ≥0∞) : EReal) < ((⨆ i, f i : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hγ]; exact hc
      obtain ⟨i, hi⟩ := lt_iSup_iff.mp (EReal.coe_ennreal_lt_coe_ennreal_iff.mp h1)
      have h2 := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hi
      rw [EReal.coe_ennreal_ofReal, max_eq_left hγ] at h2
      exact lt_iSup_iff.mpr ⟨i, h2⟩
  | top => exact False.elim (not_top_lt hc)

/-- **Upper semi-analyticity of the continuation envelope** (`prop:continuation-envelope-usa`):
for measurable `Phi`, Borel convex `S`, and nonnegative process `E`, the continuation value
`x^t ↦ sup_{Q ∈ ℋ_{Φ, S}^∞} sup_{τ ∈ 𝒯_*} E_Q[(E^{x^t})_τ]` is upper semi-analytic on `X^t`. -/
theorem upperSemianalytic_continuationEnvelope [MeasurableSpace X] [StandardBorelSpace X]
    {Phi : X → Fin m → ℝ} (hPhi : Measurable Phi) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S) (hS_conv : Convex ℝ S)
    {E : (s : ℕ) → (Fin s → X) → ℝ≥0∞} (hE : IsNonnegProcess E) (t : ℕ) :
    UpperSemianalytic fun x : Fin t → X ↦
      ((⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
        ∫⁻ ω, evalProcessAt (shiftProcess E x) τ.1 ω ∂Q : ℝ≥0∞) : EReal) := by
  by_cases hne : (singleHyp Phi S).Nonempty
  · have hd : 1 ≤ coarseDim Phi S := one_le_coarseDim hPhi hne
    let d := coarseDim Phi S
    have hstep (T : ℕ) (x : Fin t → X) :
        (⨆ τ : {τ : (ℕ → X) → WithTop ℕ //
            IsStoppingTime (seqFiltration X) τ ∧ ∀ ω, τ ω ≤ ((T + 1 : ℕ) : WithTop ℕ)},
          ⨆ θ : finTreeParamSet Phi S (T + 1),
            ∫⁻ y, finStoppedEval (shiftProcess E x) τ.1 y ∂(finTreeMeasure Phi S (T + 1) θ.1)) =
        ⨆ M : FinTreeMask d (T + 1), ⨆ θ : finTreeParamSet Phi S (T + 1),
          maskEval (shiftProcess E x) M θ.1 := by
      refine le_antisymm (iSup_le fun ⟨τ, hτ, hb⟩ ↦ iSup_le fun ⟨θ, hθ⟩ ↦ ?_)
        (iSup_le fun M ↦ iSup_le fun ⟨θ, hθ⟩ ↦ ?_)
      · rw [maskEval_inducedMask_eq hd (hE.shift x) hτ hb hθ]
        exact le_iSup_of_le (inducedMask τ hτ θ) (le_iSup_of_le ⟨θ, hθ⟩ le_rfl)
      · obtain ⟨τ, hτ, hb, rfl⟩ := inducedMask_surjective T M hθ
        rw [← maskEval_inducedMask_eq hd (hE.shift x) hτ hb hθ]
        exact le_iSup_of_le ⟨τ, hτ, hb⟩ (le_iSup_of_le ⟨θ, hθ⟩ le_rfl)
    have hrewrite : (fun x : Fin t → X ↦
        ((⨆ Q ∈ condHyp Phi S, ⨆ τ : {τ // IsBoundedStoppingTime τ},
          ∫⁻ ω, evalProcessAt (shiftProcess E x) τ.1 ω ∂Q : ℝ≥0∞) : EReal)) =
        fun x ↦ ⨆ T : ℕ, ⨆ M : FinTreeMask d (T + 1), ⨆ θ : finTreeParamSet Phi S (T + 1),
          ((maskEval (shiftProcess E x) M θ.1 : ℝ≥0∞) : EReal) := by
      ext x
      rw [iSup_condHyp_evalProcessAt_eq_finCoarse hPhi hS_conv (hE.shift x)]
      simp_rw [hstep]
      have (T : ℕ) : Nonempty (finTreeParamSet Phi S (T + 1)) :=
        (nonempty_finTreeParamSet hPhi hS_conv hne (T + 1)).to_subtype
      rw [toEReal_iSup_of_nonempty]
      refine iSup_congr fun T ↦ ?_
      rw [toEReal_iSup_of_nonempty]
      refine iSup_congr fun M ↦ ?_
      exact toEReal_iSup_of_nonempty _
    rw [hrewrite]
    refine UpperSemianalytic.iSup_ereal fun T ↦ UpperSemianalytic.iSup_ereal fun M ↦ ?_
    have : StandardBorelSpace (finTreeParamSet Phi S (T + 1)) :=
      standardBorelSpace_finTreeParamSet hPhi hS hS_conv (T + 1)
    have hmeas : Measurable fun p : (Fin t → X) × finTreeParamSet Phi S (T + 1) ↦
        ((maskEval (shiftProcess E p.1) M p.2.1 : ℝ≥0∞) : EReal) := by
      refine continuous_coe_ennreal_ereal.measurable.comp ?_
      simp_rw [maskEval_def]
      refine Finset.measurable_sum _ fun v _ ↦ ?_
      have hp1 : Measurable fun p : (Fin t → X) × finTreeParamSet Phi S (T + 1) ↦
          ENNReal.ofReal (finTreePathProb p.2.1 v) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_finTreePathProb v).comp (measurable_subtype_coe.comp measurable_snd))
      have hp2 : Measurable fun p : (Fin t → X) × finTreeParamSet Phi S (T + 1) ↦
          shiftProcess E p.1 v.1.1 (finTreeTrace p.2.1 v) := by
        simp_rw [shiftProcess_apply]
        refine ((isNonnegProcess_iff.mp hE) (t + v.1.1)).comp (Measurable.of_eval fun i ↦ ?_)
        refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
        · simp only [Fin.append_left]
          exact (measurable_pi_apply j).comp measurable_fst
        · simp only [Fin.append_right]
          exact (measurable_pi_apply k).comp
            ((measurable_finTreeTrace v).comp (measurable_subtype_coe.comp measurable_snd))
      exact hp1.mul hp2
    exact hmeas.upperSemianalytic.iSup_prod_ereal
  · have hemp : condHyp Phi S = ∅ := Set.eq_empty_of_forall_notMem fun Q hQ ↦
      hne ⟨_, map_eval_zero_mem_singleHyp_of_mem_condHyp hPhi hQ⟩
    simpa [hemp] using upperSemianalytic_const ((0 : ℝ≥0∞) : EReal)

end ContinuationEnvelope

end Papers.arxiv_2606_06769
