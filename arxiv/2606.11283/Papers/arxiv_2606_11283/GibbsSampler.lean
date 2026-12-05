module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.DynamicProgram
public import Papers.arxiv_2606_11283.IPMWU
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Top-Down Gibbs Sampling on Nice Tree Decompositions (arXiv:2606.11283)

Formalization of Section 6 (`sec:Gibbs_sampling`, `main.tex:702-808`) of Ghazi, Guzmán, Kamath,
Knop, Kumar, and Manurangsi (`arXiv:2606.11283`), including literal Algorithm 3
(`alg:perfect_gibbs_sampler`) and Case-2 public refutations of `lem:cond_proba`
(`main.tex:714-718`) and `thm:Gibbs_sampler_correctness_runtime` (`main.tex:780-782`) on the
optimal width-1 nice tree decomposition `orNiceTD` of `or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`).

## Main definitions

* `sampleBoolWeighted`: two-outcome weighted Bernoulli distribution on `Bool`.
* `gibbsSamplerTree`: literal top-down Algorithm 3 (`alg:perfect_gibbs_sampler`,
  `main.tex:722-779`), parameterized by any DP table `Ttable`.

## Main results

* **Case-2 public refutations** (on standard Lean axioms, sharing the standing-hypothesis witness
  `orNiceTD_standing_hypotheses_witness` from `DynamicProgram.lean`):
  * `not_cond_proba` (`lem:cond_proba`, `main.tex:714-718`).
  * `not_gibbs_sampler_exact_of_dpTable`, `not_gibbs_sampler_exact_of_valueFunc`
    (`thm:Gibbs_sampler_correctness_runtime`, `main.tex:780-782`).
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Section 6: Literal Top-Down Algorithm 3 (`alg:perfect_gibbs_sampler`) -/

/-- Sample a Boolean `b` with probability proportional to `(wFalse, wTrue)` in `ℝ≥0` (defaulting
to `false` if both weights vanish). -/
noncomputable def sampleBoolWeighted (wFalse wTrue : ℝ≥0) : PMF Bool :=
  if h : (wFalse : ℝ) + (wTrue : ℝ) = 0 then
    PMF.pure false
  else
    PMF.ofFintype (fun b : Bool ↦
      ENNReal.ofReal ((if b then (wTrue : ℝ) else (wFalse : ℝ)) / ((wFalse : ℝ) + (wTrue : ℝ))))
      (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
          add_comm (wTrue : ℝ) (wFalse : ℝ), div_self h, ENNReal.ofReal_one])

/-- **Literal Algorithm 3 (`alg:perfect_gibbs_sampler`, `main.tex:722-779`)**: top-down DFS
sampler over a nice tree `T`, parameterized by any sum-product DP table `Ttable` (allowing
instantiation with either `dpNiceTree` or `valueFunc`). -/
noncomputable def gibbsSamplerTree {ι : Type*} [DecidableEq ι] {d : ℕ}
    (z : ι → ℝ) (Ttable : ∀ S : SimpleGraph.NiceTree (Fin d ⊕ ι), BagState S → ℝ≥0) :
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) → BagState T → PMF (Domain d)
  | .leaf, _ => PMF.pure (fun _ ↦ false)
  | .introduce (Sum.inl i) child, σ =>
      (gibbsSamplerTree z Ttable child (restrictBagState (Sum.inl i) child σ)).map fun y ↦
        Function.update y i (σ ⟨Sum.inl i, Finset.mem_insert_self _ _⟩)
  | .introduce (Sum.inr q) child, σ =>
      gibbsSamplerTree z Ttable child (restrictBagState (Sum.inr q) child σ)
  | .forget (Sum.inl i) child, σ =>
      let σ0 := extendBagState (Sum.inl i) child σ false
      let σ1 := extendBagState (Sum.inl i) child σ true
      (sampleBoolWeighted (Ttable child σ0) (Ttable child σ1)).bind fun b ↦
        gibbsSamplerTree z Ttable child (if b then σ1 else σ0)
  | .forget (Sum.inr q) child, σ =>
      let σ0 := extendBagState (Sum.inr q) child σ false
      let σ1 := extendBagState (Sum.inr q) child σ true
      let w0 : ℝ≥0 := Real.toNNReal (Real.exp (z q * boolToReal false)) * Ttable child σ0
      let w1 : ℝ≥0 := Real.toNNReal (Real.exp (z q * boolToReal true)) * Ttable child σ1
      (sampleBoolWeighted w0 w1).bind fun b ↦
        gibbsSamplerTree z Ttable child (if b then σ1 else σ0)
  | .join left right, σ =>
      if hbag : left.bag = right.bag then
        (gibbsSamplerTree z Ttable left σ).bind fun yL ↦
          (gibbsSamplerTree z Ttable right (fun u ↦ σ ⟨u.1, hbag.symm.subset u.2⟩)).map fun yR i ↦
            if Sum.inl i ∈ left.subtreeVerts then yL i else yR i
      else PMF.pure (fun _ ↦ false)

private theorem or2_gibbsZ (β : ℝ) (r : Fin 1 → ℤ) :
    gibbsZ or2Query (fun q ↦ (r q : ℝ)) β = 1 + 3 * Real.exp (-β * (r 0 : ℝ)) := by
  rw [gibbsZ_eq]
  simp_rw [gibbsWeight_eq]
  let e : Domain 2 ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _
    (fun p : Bool × Bool ↦ Real.exp (-β * ((r 0 : ℝ) * boolToReal (p.1 || p.2))))
    (fun x ↦ by simp [e, or2Query_apply]), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.true_or, Bool.false_or, boolToReal_true, boolToReal_false,
    mul_one, mul_zero, Real.exp_zero]
  ring

/-! ### Case-2 Refutations of Section 6 -/

/-- **Case-2 Public Refutation of `lem:cond_proba` (`main.tex:714-718`)**:
on `or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`) and its optimal width-1 nice tree decomposition
`orNiceTD`, for EVERY `β : ℝ` (in particular every `β > 0`) and EVERY integer vector
`r : Fin 1 → ℤ`, the true conditional probability `Pr_Gibbs[f(Y) = 0 | Σ|_∅ = ∅]` equals
`1 / (1 + 3 a)` (where `a = exp(-β r_0) > 0`), whereas the RHS formula of `lem:cond_proba`
equals `1 / (1 + a) ≠ 1 / (1 + 3 a)`. -/
theorem not_cond_proba (β : ℝ) (r : Fin 1 → ℤ) :
    let z : Fin 1 → ℝ := fun q ↦ -β * (r q : ℝ)
    let ψ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (Real.exp t)
    let trueProb : ℝ :=
      ∑ x ∈ Finset.univ.filter (fun x : Domain 2 ↦ or2Query 0 x = false),
        (gibbsPMF or2Query (fun q ↦ (r q : ℝ)) β x).toReal
    let σFalse : BagState or2ChildTree := fun _ ↦ false
    let rhsProb : ℝ :=
      ((localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree σFalse *
        valueFunc ℝ≥0 or2Query z ψ or2ChildTree σFalse : ℝ≥0) : ℝ) /
      ((∑ ω : BagState or2ChildTree,
        localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree ω *
          valueFunc ℝ≥0 or2Query z ψ or2ChildTree ω : ℝ≥0) : ℝ)
    trueProb ≠ rhsProb := by
  intro z ψ trueProb σFalse rhsProb
  set a : ℝ := Real.exp (-β * (r 0 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have htrue_eq : trueProb = 1 / (1 + 3 * a) := by
    dsimp [trueProb]
    have hfilt : (Finset.univ.filter fun x : Domain 2 ↦ or2Query 0 x = false) =
        {fun _ ↦ false} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, or2Query_apply,
        Bool.or_eq_false_iff]
      constructor
      · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hfilt, Finset.sum_singleton, gibbsPMF_toReal, or2_gibbsZ, gibbsWeight_eq]
    simp [or2Query_apply, a]
  have hrhs_eq : rhsProb = 1 / (1 + a) := by
    dsimp [rhsProb, σFalse]
    have hnum : ((localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree (fun _ ↦ false) *
        valueFunc ℝ≥0 or2Query z ψ or2ChildTree (fun _ ↦ false) : ℝ≥0) : ℝ) = 4 := by
      dsimp only [ψ]
      rw [or2_valueFunc_child]
      have hloc : localScore ℝ≥0 z (fun t ↦ Real.toNNReal (Real.exp t)) or2ChildTree orNiceTD.tree
          (fun _ ↦ false) = 1 := by
        rw [localScore_eq_prod, orNiceTD.bag_root]
        have hset : (Finset.univ.filter fun q : Fin 1 ↦
            Sum.inr q ∈ or2ChildTree.bag ∧ Sum.inr q ∉ (∅ : Finset (Fin 2 ⊕ Fin 1))) = {0} := by
          decide
        rw [hset, Finset.prod_singleton, dite_eq_left (by decide)]
        simp
      rw [hloc]; norm_num
    have hden : ((∑ ω : BagState or2ChildTree,
        localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree ω *
          valueFunc ℝ≥0 or2Query z ψ or2ChildTree ω : ℝ≥0) : ℝ) = 4 + 4 * a := by
      have hsum : ∑ ω : BagState or2ChildTree,
          localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree ω *
            valueFunc ℝ≥0 or2Query z ψ or2ChildTree ω =
          4 + 4 * Real.toNNReal (Real.exp (z 0)) := by
        dsimp only [ψ]
        simp_rw [or2_valueFunc_child]
        let e : BagState or2ChildTree ≃ Bool :=
          { toFun := fun σ ↦ σ ⟨Sum.inr 0, by decide⟩
            invFun := fun b _ ↦ b
            left_inv := fun σ ↦ by
              ext ⟨v, hv⟩
              rw [or2ChildTree_bag, Finset.mem_singleton] at hv
              subst hv; rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.sum_equiv e _ (fun b ↦ Real.toNNReal (Real.exp (z 0 * boolToReal b)) * 4)
          fun σ ↦ by
            congr 1; rw [localScore_eq_prod, orNiceTD.bag_root]
            have hset : (Finset.univ.filter fun q : Fin 1 ↦
                Sum.inr q ∈ or2ChildTree.bag ∧
                  Sum.inr q ∉ (∅ : Finset (Fin 2 ⊕ Fin 1))) = {0} := by decide
            rw [hset, Finset.prod_singleton, dite_eq_left (by decide)]; rfl]
        simp only [Fintype.sum_bool, boolToReal_true, boolToReal_false, mul_one, mul_zero,
          Real.exp_zero, Real.toNNReal_one]
        ring
      rw [hsum]
      push_cast
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [NNReal.coe_mul] at hnum
    rw [hnum, hden]
    have h1a : (1 : ℝ) + a ≠ 0 := by positivity
    field_simp
  rw [htrue_eq, hrhs_eq]
  intro heq
  have hd1 : (1 : ℝ) + 3 * a ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + a ≠ 0 := by positivity
  have h1 := (div_eq_div_iff hd1 hd2).mp heq
  linarith

private theorem sampleBoolWeighted_apply_toReal {w0 w1 : ℝ≥0} (hpos : 0 < (w0 : ℝ) + (w1 : ℝ))
    (b : Bool) :
    (sampleBoolWeighted w0 w1 b).toReal =
      (if b then (w1 : ℝ) else (w0 : ℝ)) / ((w0 : ℝ) + (w1 : ℝ)) := by
  unfold sampleBoolWeighted
  rw [dite_eq_right hpos.ne', PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

private theorem gibbsSampler_or2_chain_prob_false (z : Fin 1 → ℝ)
    (Ttable : ∀ S : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1), BagState S → ℝ≥0)
    (wF wT : ℝ≥0) (hwF : 0 < (wF : ℝ)) (hwT : 0 < (wT : ℝ))
    (h5 : ∀ σ : BagState or2ChildTree,
      Ttable or2ChildTree σ = if σ ⟨Sum.inr 0, by decide⟩ = false then wF else wT)
    (h4 : ∀ σ : BagState (.introduce (Sum.inl 1) (.forget (Sum.inl 0)
        (.introduce (Sum.inl 0) (.introduce (Sum.inr 0) .leaf)))),
      (σ ⟨Sum.inr 0, by decide⟩ = false →
        Ttable _ σ = if σ ⟨Sum.inl 1, by decide⟩ = true then 0 else Ttable _ σ) ∧
      (σ ⟨Sum.inr 0, by decide⟩ = false ∧ σ ⟨Sum.inl 1, by decide⟩ = false →
        0 < (Ttable _ σ : ℝ)) ∧
      (σ ⟨Sum.inr 0, by decide⟩ = true → ∃ c : ℝ≥0, 0 < (c : ℝ) ∧
        Ttable _ σ = c ∧
        Ttable _ (fun u ↦ if u.1 = Sum.inl 1 then !σ ⟨Sum.inl 1, by decide⟩ else σ u) = c))
    (h2 : ∀ σ : BagState (.introduce (Sum.inl 0) (.introduce (Sum.inr 0) .leaf)),
      (σ ⟨Sum.inr 0, by decide⟩ = false →
        Ttable _ σ = if σ ⟨Sum.inl 0, by decide⟩ = true then 0 else Ttable _ σ) ∧
      (σ ⟨Sum.inr 0, by decide⟩ = false ∧ σ ⟨Sum.inl 0, by decide⟩ = false →
        0 < (Ttable _ σ : ℝ)) ∧
      (σ ⟨Sum.inr 0, by decide⟩ = true → ∃ c : ℝ≥0, 0 < (c : ℝ) ∧
        Ttable _ σ = c ∧
        Ttable _ (fun u ↦ if u.1 = Sum.inl 0 then !σ ⟨Sum.inl 0, by decide⟩ else σ u) = c))
    (σ₀ : BagState orNiceTD.tree) :
    (gibbsSamplerTree z Ttable orNiceTD.tree σ₀ (fun _ ↦ false)).toReal =
      ((wF : ℝ) + (Real.exp (z 0) * (wT : ℝ)) / 4) /
        ((wF : ℝ) + Real.exp (z 0) * (wT : ℝ)) := by
  generalize hT : orNiceTD.tree = T at σ₀ ⊢
  rw [orNiceTD_tree] at hT
  subst hT
  let t1 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inr 0) .leaf
  let t2 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 0) t1
  let t3 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .forget (Sum.inl 0) t2
  let t4 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 1) t3
  set x0 : Domain 2 := fun _ ↦ false
  have hstep1 : ∀ σ : BagState t1, gibbsSamplerTree z Ttable t1 σ = PMF.pure x0 := by
    intro σ
    simp [t1, gibbsSamplerTree, x0]
  have hstep2 : ∀ σ : BagState t2,
      gibbsSamplerTree z Ttable t2 σ =
        PMF.pure (Function.update x0 0 (σ ⟨Sum.inl 0, by decide⟩)) := by
    intro σ
    simp only [t2, gibbsSamplerTree, hstep1]
    ext y
    rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single x0]
    · simp [PMF.pure_apply]
    · intro a ha; simp [PMF.pure_apply, ha]
  have hstep3 : ∀ σ : BagState t3,
      (gibbsSamplerTree z Ttable t3 σ x0).toReal =
        if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 1 / 2 := by
    intro σ
    change (((sampleBoolWeighted (Ttable t2 (extendBagState (Sum.inl 0) t2 σ false))
        (Ttable t2 (extendBagState (Sum.inl 0) t2 σ true))).bind fun b ↦
      gibbsSamplerTree z Ttable t2
        (if b then extendBagState (Sum.inl 0) t2 σ true
          else extendBagState (Sum.inl 0) t2 σ false)) x0).toReal = _
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, hstep2, PMF.pure_apply, extendBagState_apply_self]
    have hupd_f : Function.update x0 0 false = x0 := by ext i; fin_cases i <;> rfl
    have hupd_t : x0 ≠ Function.update x0 0 true := by
      intro h; have := congrFun h 0; simp [x0] at this
    simp only [hupd_f, hupd_t, ↓reduceIte, mul_one, mul_zero, zero_add]
    cases huf : σ ⟨Sum.inr 0, by decide⟩
    · simp only [↓reduceIte]
      have h2t := (h2 (extendBagState (Sum.inl 0) t2 σ true)).1
      have h2f := (h2 (extendBagState (Sum.inl 0) t2 σ false)).2.1
      have hT0 : Ttable t2 (extendBagState (Sum.inl 0) t2 σ true) = 0 := by
        have := h2t (by rw [extendBagState_apply_ne _ _ _ _ _ _ (by decide)]; exact huf)
        rw [extendBagState_apply_self] at this
        simpa using this
      have hFpos : 0 < (Ttable t2 (extendBagState (Sum.inl 0) t2 σ false) : ℝ) :=
        h2f ⟨by rw [extendBagState_apply_ne _ _ _ _ _ _ (by decide)]; exact huf,
          by rw [extendBagState_apply_self]⟩
      rw [hT0, sampleBoolWeighted_apply_toReal
        (by simp only [NNReal.coe_zero, add_zero]; exact hFpos)]
      simp [hFpos.ne']
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨c, hcpos, hc0, hc1⟩ := (h2 (extendBagState (Sum.inl 0) t2 σ false)).2.2
        (by rw [extendBagState_apply_ne _ _ _ _ _ _ (by decide)]; exact huf)
      have heq_ext : (fun u : {v // v ∈ t2.bag} ↦
          if u.1 = Sum.inl 0 then !(extendBagState (Sum.inl 0) t2 σ false ⟨Sum.inl 0, by decide⟩)
          else extendBagState (Sum.inl 0) t2 σ false u) =
          extendBagState (Sum.inl 0) t2 σ true := by
        ext ⟨v, hv⟩
        by_cases h : v = Sum.inl 0
        · subst h
          rw [ite_eq_left rfl, extendBagState_apply_self, extendBagState_apply_self]
          rfl
        · rw [ite_eq_right h, extendBagState_apply_ne _ _ _ _ _ _ h,
            extendBagState_apply_ne _ _ _ _ _ _ h]
      rw [heq_ext] at hc1
      rw [hc0, hc1, sampleBoolWeighted_apply_toReal (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp
      ring
  have hstep4 : ∀ σ : BagState t4,
      (gibbsSamplerTree z Ttable t4 σ x0).toReal =
        if σ ⟨Sum.inl 1, by decide⟩ = true then 0
        else if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 1 / 2 := by
    intro σ
    change ((gibbsSamplerTree z Ttable t3 (restrictBagState (Sum.inl 1) t3 σ)).map
      (fun y ↦ Function.update y 1 (σ ⟨Sum.inl 1, by decide⟩)) x0).toReal = _
    rw [PMF.map_apply, tsum_fintype]
    cases hx1 : σ ⟨Sum.inl 1, by decide⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsupp : ∀ y : Domain 2,
          y 1 = true → gibbsSamplerTree z Ttable t3 (restrictBagState (Sum.inl 1) t3 σ) y = 0 := by
        intro y hy1
        change ((sampleBoolWeighted _ _).bind fun b ↦
          gibbsSamplerTree z Ttable t2 _) y = 0
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        simp only [hstep2, PMF.pure_apply]
        have hne : ∀ b : Bool, y ≠ Function.update x0 0 b := by
          intro b h; have := congrFun h 1; simp [x0, hy1] at this
        simp [hne]
      rw [Finset.sum_eq_single x0]
      · have huf_eq : Function.update x0 1 false = x0 := by ext i; fin_cases i <;> rfl
        rw [huf_eq, ite_eq_left rfl, hstep3]
        rfl
      · intro y _ hy
        by_cases hy1 : y 1 = true
        · simp [hsupp y hy1]
        · have hy1f : y 1 = false := by cases hy' : y 1 <;> simp_all
          have hne : x0 ≠ Function.update y 1 false := by
            intro heq
            apply hy
            ext i; fin_cases i
            · have := congrFun heq 0; simpa [x0] using this.symm
            · exact hy1f
          simp [hne]
      · intro h; exact absurd (Finset.mem_univ x0) h
    · simp only [↓reduceIte]
      have hzero : ∀ y : Domain 2, x0 ≠ Function.update y 1 true := by
        intro y h
        have h1 := congrFun h 1
        simp [x0] at h1
      simp [hzero]
  have hstep5 : ∀ σ : BagState or2ChildTree,
      (gibbsSamplerTree z Ttable or2ChildTree σ x0).toReal =
        if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 1 / 4 := by
    intro σ
    have hσ1_x1 : extendBagState (Sum.inl 1) t4 σ true ⟨Sum.inl 1, by decide⟩ = true :=
      extendBagState_apply_self (Sum.inl 1) t4 σ true (by decide)
    have hσ0_x1 : extendBagState (Sum.inl 1) t4 σ false ⟨Sum.inl 1, by decide⟩ = false :=
      extendBagState_apply_self (Sum.inl 1) t4 σ false (by decide)
    have hσ1_f : extendBagState (Sum.inl 1) t4 σ true ⟨Sum.inr 0, by decide⟩ =
        σ ⟨Sum.inr 0, by decide⟩ :=
      extendBagState_apply_ne (Sum.inl 1) (Sum.inr 0) t4 σ true (by decide) (by decide)
    have hσ0_f : extendBagState (Sum.inl 1) t4 σ false ⟨Sum.inr 0, by decide⟩ =
        σ ⟨Sum.inr 0, by decide⟩ :=
      extendBagState_apply_ne (Sum.inl 1) (Sum.inr 0) t4 σ false (by decide) (by decide)
    change (((sampleBoolWeighted (Ttable t4 (extendBagState (Sum.inl 1) t4 σ false))
        (Ttable t4 (extendBagState (Sum.inl 1) t4 σ true))).bind fun b ↦
      gibbsSamplerTree z Ttable t4
        (if b then extendBagState (Sum.inl 1) t4 σ true
          else extendBagState (Sum.inl 1) t4 σ false)) x0).toReal = _
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [↓reduceIte, Bool.false_eq_true, hstep4, hσ1_x1, hσ0_x1, hσ0_f, mul_zero, zero_add]
    cases huf : σ ⟨Sum.inr 0, by decide⟩
    · simp only [↓reduceIte, mul_one]
      have h4t := (h4 (extendBagState (Sum.inl 1) t4 σ true)).1
      have h4f := (h4 (extendBagState (Sum.inl 1) t4 σ false)).2.1
      have hT0 : Ttable t4 (extendBagState (Sum.inl 1) t4 σ true) = 0 := by
        have := h4t (hσ1_f.trans huf)
        rw [hσ1_x1] at this
        simpa using this
      have hFpos : 0 < (Ttable t4 (extendBagState (Sum.inl 1) t4 σ false) : ℝ) :=
        h4f ⟨hσ0_f.trans huf, hσ0_x1⟩
      rw [hT0, sampleBoolWeighted_apply_toReal
        (by simp only [NNReal.coe_zero, add_zero]; exact hFpos)]
      simp [hFpos.ne']
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨c, hcpos, hc0, hc1⟩ := (h4 (extendBagState (Sum.inl 1) t4 σ false)).2.2
        (hσ0_f.trans huf)
      have heq_ext : (fun u : {v // v ∈ t4.bag} ↦
          if u.1 = Sum.inl 1 then !(extendBagState (Sum.inl 1) t4 σ false ⟨Sum.inl 1, by decide⟩)
          else extendBagState (Sum.inl 1) t4 σ false u) =
          extendBagState (Sum.inl 1) t4 σ true := by
        ext ⟨v, hv⟩
        by_cases h : v = Sum.inl 1
        · subst h
          rw [ite_eq_left rfl, hσ0_x1, hσ1_x1]
          rfl
        · rw [ite_eq_right h]
          exact (extendBagState_apply_ne (Sum.inl 1) v t4 σ false hv h).trans
            (extendBagState_apply_ne (Sum.inl 1) v t4 σ true hv h).symm
      rw [heq_ext] at hc1
      rw [hc0, hc1, sampleBoolWeighted_apply_toReal (by linarith)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp
      ring
  have hr0_f : extendBagState (Sum.inr 0) or2ChildTree σ₀ false ⟨Sum.inr 0, by decide⟩ = false :=
    extendBagState_apply_self (Sum.inr 0) or2ChildTree σ₀ false (by decide)
  have hr1_f : extendBagState (Sum.inr 0) or2ChildTree σ₀ true ⟨Sum.inr 0, by decide⟩ = true :=
    extendBagState_apply_self (Sum.inr 0) or2ChildTree σ₀ true (by decide)
  change (((sampleBoolWeighted
      (Real.toNNReal (Real.exp (z 0 * boolToReal false)) *
        Ttable or2ChildTree (extendBagState (Sum.inr 0) or2ChildTree σ₀ false))
      (Real.toNNReal (Real.exp (z 0 * boolToReal true)) *
        Ttable or2ChildTree (extendBagState (Sum.inr 0) or2ChildTree σ₀ true))).bind fun b ↦
    gibbsSamplerTree z Ttable or2ChildTree
      (if b then extendBagState (Sum.inr 0) or2ChildTree σ₀ true
        else extendBagState (Sum.inr 0) or2ChildTree σ₀ false)) x0).toReal = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hstep5, h5, hr0_f, hr1_f,
    boolToReal_false, boolToReal_true, mul_zero, mul_one, Real.exp_zero, Real.toNNReal_one,
    one_mul]
  have ha_pos : 0 < Real.exp (z 0) := Real.exp_pos _
  have hsum_pos : 0 < (wF : ℝ) + ((Real.toNNReal (Real.exp (z 0)) * wT : ℝ≥0) : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ ha_pos.le]
    positivity
  rw [sampleBoolWeighted_apply_toReal hsum_pos true, sampleBoolWeighted_apply_toReal hsum_pos false]
  simp only [↓reduceIte, Bool.false_eq_true]
  push_cast
  rw [Real.coe_toNNReal _ ha_pos.le]
  ring

/-- **Case-2 Public Refutation of `thm:Gibbs_sampler_correctness_runtime`** (with Algorithm 2 DP
table, `main.tex:780-782`): on `or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`) and its optimal width-1
nice tree decomposition `orNiceTD`, for EVERY `β : ℝ` (in particular every `β > 0`) and EVERY
`r : Fin 1 → ℤ`, Algorithm 3 (`alg:perfect_gibbs_sampler`) using Algorithm 2's DP table outputs
`(false, false)` with probability `(1 + a) / (1 + 4 a)` (`a = exp(-β r_0) > 0`), whereas the true
Gibbs probability is `1 / (1 + 3 a)`. -/
theorem not_gibbs_sampler_exact_of_dpTable (β : ℝ) (r : Fin 1 → ℤ)
    (σ₀ : BagState orNiceTD.tree) :
    let z : Fin 1 → ℝ := fun q ↦ -β * (r q : ℝ)
    let ψ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (Real.exp t)
    gibbsSamplerTree z (dpNiceTree ℝ≥0 or2Query z ψ) orNiceTD.tree σ₀ ≠
      gibbsPMF or2Query (fun q ↦ (r q : ℝ)) β := by
  intro z ψ heq
  set a : ℝ := Real.exp (-β * (r 0 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have hpt := congrArg (fun p : PMF (Domain 2) ↦ (p (fun _ ↦ false)).toReal) heq
  have hdp := dpNiceTree_or2_eval z
  have h2eq := hdp.2.1
  have h4eq := hdp.2.2.2.1
  have h5eq := hdp.2.2.2.2.1
  have hL : (gibbsSamplerTree z (dpNiceTree ℝ≥0 or2Query z ψ) orNiceTD.tree σ₀
      (fun _ ↦ false)).toReal = (1 + a) / (1 + 4 * a) := by
    have h := gibbsSampler_or2_chain_prob_false z (dpNiceTree ℝ≥0 or2Query z ψ) 1 4
      one_pos (by norm_num) h5eq
      (fun σ ↦ by
        refine ⟨fun hf ↦ by rw [h4eq σ]; simp [hf],
          fun ⟨hf, hx1⟩ ↦ by rw [h4eq σ]; simp [hf, hx1],
          fun ht ↦ ⟨2, by norm_num, by rw [h4eq σ]; simp [ht],
            by rw [h4eq _]; simp [ht]⟩⟩)
      (fun σ ↦ by
        refine ⟨fun hf ↦ by rw [h2eq σ]; simp [hf],
          fun ⟨hf, hx0⟩ ↦ by rw [h2eq σ]; simp [hf, hx0],
          fun ht ↦ ⟨1, one_pos, by rw [h2eq σ]; simp [ht],
            by rw [h2eq _]; simp [ht]⟩⟩)
      σ₀
    rw [h]
    dsimp [z, a]
    ring
  have hR : (gibbsPMF or2Query (fun q ↦ (r q : ℝ)) β (fun _ ↦ false)).toReal =
      1 / (1 + 3 * a) := by
    rw [gibbsPMF_toReal, or2_gibbsZ, gibbsWeight_eq]
    simp [or2Query_apply, a]
  rw [hL, hR] at hpt
  have hd1 : (1 : ℝ) + 4 * a ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + 3 * a ≠ 0 := by positivity
  have hcross := (div_eq_div_iff hd1 hd2).mp hpt
  nlinarith

/-- **Case-2 Public Refutation of `thm:Gibbs_sampler_correctness_runtime` (with `def:value_function`
table, `main.tex:780-782`)**: even if Algorithm 3 (`alg:perfect_gibbs_sampler`) is fed the exact
table of `def:value_function` (`valueFunc`), on `or2Query` and `orNiceTD`, for EVERY `β : ℝ` and
`r : Fin 1 → ℤ`, it outputs `(false, false)` with probability `(1 + a / 4) / (1 + a)` instead of
`1 / (1 + 3 a)`. -/
theorem not_gibbs_sampler_exact_of_valueFunc (β : ℝ) (r : Fin 1 → ℤ)
    (σ₀ : BagState orNiceTD.tree) :
    let z : Fin 1 → ℝ := fun q ↦ -β * (r q : ℝ)
    let ψ : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (Real.exp t)
    gibbsSamplerTree z (valueFunc ℝ≥0 or2Query z ψ) orNiceTD.tree σ₀ ≠
      gibbsPMF or2Query (fun q ↦ (r q : ℝ)) β := by
  intro z ψ heq
  set a : ℝ := Real.exp (-β * (r 0 : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have hpt := congrArg (fun p : PMF (Domain 2) ↦ (p (fun _ ↦ false)).toReal) heq
  set t1 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inr 0) .leaf
  set t2 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 0) t1
  set t3 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .forget (Sum.inl 0) t2
  set t4 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 1) t3
  have hv4 : ∀ σ : BagState t4, valueFunc ℝ≥0 or2Query z ψ t4 σ =
      if σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0 else 2 := by
    intro σ
    have hforg : forgottenFuncs t4 = ∅ := by decide
    by_cases hbad : σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent or2Query t4 σ := by
        intro hc; rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy1 := (hy 1 (by decide)).trans hbad.1
        simp [or2Query_apply, hy1, hbad.2] at hfy
      rw [valueFunc_of_not_isConsistent ℝ≥0 or2Query z ψ t4 σ hnot, ite_eq_left hbad]
    · have hc : IsConsistent or2Query t4 σ := by
        intro q hq
        have hq0 : q = 0 := Subsingleton.elim q 0
        subst hq0
        cases hx1 : σ ⟨Sum.inl 1, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then true else false, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact absurd ⟨hx1, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
      rw [valueFunc_of_isConsistent ℝ≥0 or2Query z ψ t4 σ hc, ite_eq_right hbad, hforg]
      simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      let e : ({i : Fin 2 // Sum.inl i ∈ t4.subtreeVerts} → Bool) ≃ Bool × Bool :=
        { toFun := fun y ↦ (y ⟨0, by decide⟩, y ⟨1, by decide⟩)
          invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
          left_inv := fun y ↦ by ext ⟨i, hi⟩; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hcard : (Finset.univ.filter fun y : {i : Fin 2 // Sum.inl i ∈ t4.subtreeVerts} → Bool ↦
          ∀ (i : Fin 2) (hi : Sum.inl i ∈ t4.bag),
            y ⟨i, t4.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩).card = 2 := by
        have hbi : (Finset.univ.filter fun y : {i : Fin 2 // Sum.inl i ∈ t4.subtreeVerts} → Bool ↦
            ∀ (i : Fin 2) (hi : Sum.inl i ∈ t4.bag),
              y ⟨i, t4.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩).card =
            (Finset.univ.filter fun p : Bool × Bool ↦ p.2 = σ ⟨Sum.inl 1, by decide⟩).card := by
          refine Finset.card_bij (fun y _ ↦ e y) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact hy 1 (by decide)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro i hi
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · simpa [e] using hp
        rw [hbi]
        cases σ ⟨Sum.inl 1, by decide⟩ <;> decide
      rw [hcard]; norm_num
  have hv2 : ∀ σ : BagState t2, valueFunc ℝ≥0 or2Query z ψ t2 σ =
      if σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0 else 1 := by
    intro σ
    have hforg : forgottenFuncs t2 = ∅ := by decide
    by_cases hbad : σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent or2Query t2 σ := by
        intro hc; rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy0 := (hy 0 (by decide)).trans hbad.1
        simp [or2Query_apply, hy0, hbad.2] at hfy
      rw [valueFunc_of_not_isConsistent ℝ≥0 or2Query z ψ t2 σ hnot, ite_eq_left hbad]
    · have hc : IsConsistent or2Query t2 σ := by
        intro q hq
        have hq0 : q = 0 := Subsingleton.elim q 0
        subst hq0
        cases hx0 : σ ⟨Sum.inl 0, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then false else true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact absurd ⟨hx0, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      rw [valueFunc_of_isConsistent ℝ≥0 or2Query z ψ t2 σ hc, ite_eq_right hbad, hforg]
      simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun y : {i : Fin 2 // Sum.inl i ∈ t2.subtreeVerts} → Bool ↦
          ∀ (i : Fin 2) (hi : Sum.inl i ∈ t2.bag),
            y ⟨i, t2.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ ↦ σ ⟨Sum.inl 0, by decide⟩, ?_⟩
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy
          ext ⟨i, hi⟩
          fin_cases i
          · exact hy 0 (by decide)
          · simp [t2, t1, SimpleGraph.NiceTree.subtreeVerts] at hi
        · rintro rfl i hi
          fin_cases i
          · rfl
          · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi
      rw [hcard]; norm_num
  dsimp only [t4, t3, t2, t1] at hv4 hv2
  have hL : (gibbsSamplerTree z (valueFunc ℝ≥0 or2Query z ψ) orNiceTD.tree σ₀
      (fun _ ↦ false)).toReal = (4 + a) / (4 + 4 * a) := by
    have h := gibbsSampler_or2_chain_prob_false z (valueFunc ℝ≥0 or2Query z ψ) 4 4
      (by norm_num) (by norm_num)
      (fun σ ↦ by dsimp only [ψ]; rw [or2_valueFunc_child]; split_ifs <;> rfl)
      (fun σ ↦ by
        refine ⟨fun hf ↦ by rw [hv4 σ]; simp [hf],
          fun ⟨hf, hx1⟩ ↦ by rw [hv4 σ]; simp [hf, hx1],
          fun ht ↦ ⟨2, by norm_num, by rw [hv4 σ]; simp [ht],
            by rw [hv4 _]; simp [ht]⟩⟩)
      (fun σ ↦ by
        refine ⟨fun hf ↦ by rw [hv2 σ]; simp [hf],
          fun ⟨hf, hx0⟩ ↦ by rw [hv2 σ]; simp [hf, hx0],
          fun ht ↦ ⟨1, one_pos, by rw [hv2 σ]; simp [ht],
            by rw [hv2 _]; simp [ht]⟩⟩)
      σ₀
    rw [h]
    dsimp [z, a]
    ring
  have hR : (gibbsPMF or2Query (fun q ↦ (r q : ℝ)) β (fun _ ↦ false)).toReal =
      1 / (1 + 3 * a) := by
    rw [gibbsPMF_toReal, or2_gibbsZ, gibbsWeight_eq]
    simp [or2Query_apply, a]
  rw [hL, hR] at hpt
  have hd1 : (4 : ℝ) + 4 * a ≠ 0 := by positivity
  have hd2 : (1 : ℝ) + 3 * a ≠ 0 := by positivity
  have hcross := (div_eq_div_iff hd1 hd2).mp hpt
  nlinarith

end Papers.arxiv_2606_11283
