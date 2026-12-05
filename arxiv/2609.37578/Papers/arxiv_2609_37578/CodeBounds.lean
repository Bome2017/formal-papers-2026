module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.SIDCodeBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Bounds for SID and PID Deletion-Correcting Permutation Codes

Formalizes Section 2.3 (`thm:prelim-bounds`) and Appendix A (`app:proof-thm-bounds`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`),
combining the SID bounds from `SIDCodeBounds.lean` with the PID upper and lower bounds.

## Main declarations

- `maxSIDCodeSize_le_factorial_sub`, `maxSIDCodeSize_upper_asymptotic`,
  `maxPIDCodeSize_upper_asymptotic`: sphere-packing / projection upper bounds
  $M_{\mathrm{PID}}(m, t) \le M_{\mathrm{SID}}(m, t) \le (m - t)! = O_t(m! / m^t)$.
- `onePointRep`, `applyRepSeq`, `isLeast_repSeq_length_eq_permPatternDist`: two-order one-point
  replacement characterization of pattern distance $d_{\mathrm{P}}(\pi, \sigma)$
  (`lem:replacement-characterization-app`).
- `PointLabel`, `repPerm`, `repLabel`, `closeRepSeqs`, `card_closeRepSeqs_le`: labeled-point
  tracking and close-endpoint replacement count $|\mathcal{R}_h(\pi, t)| = O_t(m^{t + 2h})$
  (`lem:close-endpoint-app`).
- `pidConfusabilityGraph_degree_le`, `pidConfusabilityGraph_card_triangles_le`,
  `maxPIDCodeSize_lower_asymptotic`: degree bound $O_t(m^{3t})$, triangle count
  $O_t(m! m^{5t})$, and Bollobás lower bound
  $M_{\mathrm{PID}}(m, t) = \Omega_t(m! \log_2 m / m^{3t})$ (Appendix A.2).
- `prelim_bounds_sid_and_pid`: combined four-sided asymptotic bounds (`thm:prelim-bounds`).

## Source correspondence

- `main_paper/notation.tex` lines 121–138 (`thm:prelim-bounds`).
- `Appendix/lower_bound.tex` (`app:proof-thm-bounds`, `lem:replacement-characterization-app`,
  `lem:close-endpoint-app`, triangle count, and Bollobás independence-number reduction).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

private lemma orderEmbOfFin_cast_pid {α : Type*} [LinearOrder α] {a b : ℕ} (S : Finset α)
    (ha : S.card = a) (hb : S.card = b) (i : Fin a) (j : Fin b) (hij : i.val = j.val) :
    S.orderEmbOfFin ha i = S.orderEmbOfFin hb j := by
  subst ha hb
  exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hij)

private lemma sidAdj_pid_iff {m t : ℕ} (π σ : Equiv.Perm (Fin m)) :
    (sidConfusabilityGraph m t).Adj π σ ↔
      π ≠ σ ∧ ¬ Disjoint (sidDescendantsExact t π) (sidDescendantsExact t σ) := Iff.rfl

private lemma pidAdj_iff {m t : ℕ} (π σ : Equiv.Perm (Fin m)) :
    (pidConfusabilityGraph m t).Adj π σ ↔
      π ≠ σ ∧ ¬ Disjoint (pidDescendantsExact t π) (pidDescendantsExact t σ) := Iff.rfl

private lemma maxSIDCodeSize_def' (m t : ℕ) :
    maxSIDCodeSize m t = (sidConfusabilityGraph m t).indepNum := rfl

private lemma maxPIDCodeSize_def' (m t : ℕ) :
    maxPIDCodeSize m t = (pidConfusabilityGraph m t).indepNum := rfl

/-! ### 1. Upper Bounds on $M_{\mathrm{SID}}(m, t)$ and $M_{\mathrm{PID}}(m, t)$ -/

/-- Exact projection upper bound: for $t \le m$, $M_{\mathrm{SID}}(m, t) \le (m - t)!$. -/
theorem maxSIDCodeSize_le_factorial_sub {m t : ℕ} (ht : t ≤ m) :
    maxSIDCodeSize m t ≤ (m - t).factorial := by
  obtain ⟨C, hC_indep, hC_card⟩ := (sidConfusabilityGraph m t).exists_isNIndepSet_indepNum
  let delSet : Equiv.Perm (Fin m) → Finset (Fin m) := fun π ↦
    Finset.univ.filter fun i : Fin m ↦ m - t ≤ (π i).val
  have hLowCard : (Finset.univ.filter fun a : Fin m ↦ a.val < m - t).card = m - t := by
    calc (Finset.univ.filter fun a : Fin m ↦ a.val < m - t).card
        = (Finset.univ : Finset (Fin (m - t))).card := by
          symm
          refine Finset.card_bij (fun (k : Fin (m - t)) _ ↦ Fin.castLE (Nat.sub_le m t) k)
            ?_ ?_ ?_
          · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
          · intro k₁ _ k₂ _ h; exact Fin.castLE_injective (Nat.sub_le m t) h
          · intro a ha
            have hlt : a.val < m - t := (Finset.mem_filter.mp ha).2
            exact ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      _ = m - t := by simp
  have hComplCard : ∀ π : Equiv.Perm (Fin m), (delSet π)ᶜ.card = m - t := by
    intro π
    have hbij : (delSet π)ᶜ.card = (Finset.univ.filter fun a : Fin m ↦ a.val < m - t).card := by
      refine Finset.card_bij (fun i _ ↦ π i) ?_ ?_ ?_
      · intro i hi
        have hnot : ¬ (m - t ≤ (π i).val) := by
          simpa [delSet] using Finset.mem_compl.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · intro i₁ _ i₂ _ h; exact π.injective h
      · intro a ha
        have hlt : a.val < m - t := (Finset.mem_filter.mp ha).2
        refine ⟨π.symm a, Finset.mem_compl.mpr ?_, Equiv.apply_symm_apply π a⟩
        simp only [delSet, Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, true_and]
        omega
    exact hbij.trans hLowCard
  have hDelCard : ∀ π : Equiv.Perm (Fin m), (delSet π).card = t := by
    intro π
    have h := hComplCard π
    have hle := (Finset.card_le_univ (delSet π)).trans_eq (Fintype.card_fin m)
    rw [Finset.card_compl, Fintype.card_fin] at h
    omega
  let toSubFun : Equiv.Perm (Fin m) → Fin (m - t) → Fin (m - t) := fun π k ↦
    ⟨(π ((delSet π)ᶜ.orderEmbOfFin (hComplCard π) k)).val, by
      let j := (delSet π)ᶜ.orderEmbOfFin (hComplCard π) k
      have hmem : j ∉ delSet π := Finset.mem_compl.mp ((delSet π)ᶜ.orderEmbOfFin_mem _ k)
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      dsimp only [j] at hmem
      omega⟩
  have htoSub_inj : ∀ π, Function.Injective (toSubFun π) := by
    intro π k₁ k₂ hEq
    have hv : (toSubFun π k₁).val = (toSubFun π k₂).val := congrArg Fin.val hEq
    exact ((delSet π)ᶜ.orderEmbOfFin (hComplCard π)).injective (π.injective (Fin.ext hv))
  let toSubPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m - t)) := fun π ↦
    Equiv.ofBijective (toSubFun π) (Finite.injective_iff_bijective.mp (htoSub_inj π))
  have hinjOn : Set.InjOn toSubPerm (C : Set (Equiv.Perm (Fin m))) := by
    intro π₁ hπ₁ π₂ hπ₂ hEq
    by_contra hne
    have hdelEq : delSIDList (delSet π₁) π₁ = delSIDList (delSet π₂) π₂ := by
      rw [delSIDList_def, delSIDList_def]
      refine List.ext_getElem (by simp [hDelCard]) fun k hk₁ hk₂ ↦ ?_
      have hk : k < m - t := by simpa [hDelCard] using hk₁
      have hk₁' : k < m - (delSet π₁).card := by simpa using hk₁
      have hk₂' : k < m - (delSet π₂).card := by simpa using hk₂
      simp only [List.getElem_ofFn, delSID_apply]
      have h1 := orderEmbOfFin_cast_pid (delSet π₁)ᶜ
        (by rw [Finset.card_compl, Fintype.card_fin] : (delSet π₁)ᶜ.card = m - (delSet π₁).card)
        (hComplCard π₁) ⟨k, hk₁'⟩ ⟨k, hk⟩ rfl
      have h2 := orderEmbOfFin_cast_pid (delSet π₂)ᶜ
        (by rw [Finset.card_compl, Fintype.card_fin] : (delSet π₂)ᶜ.card = m - (delSet π₂).card)
        (hComplCard π₂) ⟨k, hk₂'⟩ ⟨k, hk⟩ rfl
      rw [h1, h2]
      have hkEq := congrArg (fun p : Equiv.Perm (Fin (m - t)) ↦ (p ⟨k, hk⟩).val) hEq
      exact Fin.ext hkEq
    have hadj : (sidConfusabilityGraph m t).Adj π₁ π₂ := by
      rw [sidAdj_pid_iff]
      refine ⟨hne, Finset.not_disjoint_iff.mpr ⟨delSIDList (delSet π₁) π₁, ?_, ?_⟩⟩
      · exact mem_sidDescendantsExact_iff.mpr ⟨delSet π₁, hDelCard π₁, rfl⟩
      · exact mem_sidDescendantsExact_iff.mpr ⟨delSet π₂, hDelCard π₂, hdelEq.symm⟩
    exact hC_indep hπ₁ hπ₂ hne hadj
  rw [maxSIDCodeSize_def', ← hC_card]
  calc C.card = (C.image toSubPerm).card := (Finset.card_image_of_injOn hinjOn).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (m - t)))).card := Finset.card_le_univ _
    _ = (m - t).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma pow_mul_factorial_sub_le :
    ∀ (t m : ℕ), 2 * t ≤ m → m ^ t * (m - t).factorial ≤ 2 ^ t * m.factorial := by
  intro t
  induction t with
  | zero => intro m _; simp
  | succ t ih =>
    intro m hm
    have hprev := ih m (by omega)
    have hfac : (m - t).factorial = (m - t) * (m - (t + 1)).factorial := by
      have hsub : m - t = (m - (t + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have hm_le : m ≤ 2 * (m - t) := by omega
    calc m ^ (t + 1) * (m - (t + 1)).factorial
        = m * (m ^ t * (m - (t + 1)).factorial) := by rw [pow_succ]; ring
      _ ≤ 2 * (m - t) * (m ^ t * (m - (t + 1)).factorial) :=
          Nat.mul_le_mul_right _ hm_le
      _ = 2 * (m ^ t * ((m - t) * (m - (t + 1)).factorial)) := by ring
      _ = 2 * (m ^ t * (m - t).factorial) := by rw [hfac]
      _ ≤ 2 * (2 ^ t * m.factorial) := Nat.mul_le_mul_left 2 hprev
      _ = 2 ^ (t + 1) * m.factorial := by rw [pow_succ]; ring

/-- Asymptotic upper bound for SID codes: for every fixed $t \ge 1$,
$M_{\mathrm{SID}}(m, t) = O_t(m! / m^t)$. -/
theorem maxSIDCodeSize_upper_asymptotic {t : ℕ} (_ht : 1 ≤ t) :
    ∃ C > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (maxSIDCodeSize m t : ℝ) ≤ C * ((m.factorial : ℝ) / (m : ℝ) ^ t) := by
  refine ⟨(2 : ℝ) ^ t, by positivity, max 1 (2 * t), fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm2t : 2 * t ≤ m := le_trans (le_max_right _ _) hm
  have hle_fac : (maxSIDCodeSize m t : ℝ) ≤ ((m - t).factorial : ℝ) := by
    exact_mod_cast maxSIDCodeSize_le_factorial_sub (by omega)
  have hmul_r : (m : ℝ) ^ t * ((m - t).factorial : ℝ) ≤ (2 : ℝ) ^ t * (m.factorial : ℝ) := by
    exact_mod_cast pow_mul_factorial_sub_le t m hm2t
  have hmt_pos : (0 : ℝ) < (m : ℝ) ^ t := by positivity
  have hdiv : ((m - t).factorial : ℝ) ≤ (2 : ℝ) ^ t * ((m.factorial : ℝ) / (m : ℝ) ^ t) := by
    rw [mul_div_assoc', le_div_iff₀ hmt_pos]
    linarith
  exact hle_fac.trans hdiv

/-- Asymptotic upper bound for PID codes: for every fixed $t \ge 1$,
$M_{\mathrm{PID}}(m, t) = O_t(m! / m^t)$. -/
theorem maxPIDCodeSize_upper_asymptotic {t : ℕ} (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (maxPIDCodeSize m t : ℝ) ≤ C * ((m.factorial : ℝ) / (m : ℝ) ^ t) := by
  obtain ⟨C, hC, m₀, hbound⟩ := maxSIDCodeSize_upper_asymptotic ht
  refine ⟨C, hC, m₀, fun m hm ↦ ?_⟩
  have hle : (maxPIDCodeSize m t : ℝ) ≤ (maxSIDCodeSize m t : ℝ) := by
    exact_mod_cast maxPIDCodeSize_le_maxSIDCodeSize m t
  exact hle.trans (hbound m hm)

/-! ### 2. One-Point Replacements and Replacement Characterization (Appendix A.1) -/

/-- One-point replacement $\mathrm{Rep}_{u,p,q}(\omega)$: deletes the point at position `u`,
standardizes the surviving $m - 1$ points, shifts position ranks $\ge p$ and value ranks $\ge q$
up by $1$, and inserts a fresh point at rank pair $(p, q)$. -/
def onePointRep {m : ℕ} (u p q : Fin m) (ω : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  insertShift (ω u) q * ω * insertShift p u

lemma onePointRep_def {m : ℕ} (u p q : Fin m) (ω : Equiv.Perm (Fin m)) :
    onePointRep u p q ω = insertShift (ω u) q * ω * insertShift p u := rfl

@[simp]
lemma onePointRep_apply_self {m : ℕ} (u p q : Fin m) (ω : Equiv.Perm (Fin m)) :
    onePointRep u p q ω p = q := by
  simp [onePointRep_def]

@[simp]
lemma onePointRep_apply_shift {m : ℕ} (u p q : Fin m) (ω : Equiv.Perm (Fin m)) (x : Fin m) :
    onePointRep u p q ω (insertShift u p x) = insertShift (ω u) q (ω x) := by
  simp [onePointRep_def]

/-- Explicit `Fin.succAbove` formula for `onePointRep`: surviving point `i` at `u.succAbove i`
moves to `p.succAbove i` with value `q.succAbove (std (fun j ↦ ω (u.succAbove j)) i)`. -/
theorem onePointRep_apply_succAbove {n : ℕ} (u p q : Fin (n + 1)) (ω : Equiv.Perm (Fin (n + 1)))
    (i : Fin n) :
    onePointRep u p q ω (p.succAbove i) =
      q.succAbove (std (fun j : Fin n ↦ ω (u.succAbove j)) i) := by
  have hne : ∀ j : Fin n, ω (u.succAbove j) ≠ ω u :=
    fun j h ↦ Fin.succAbove_ne u j (ω.injective h)
  let τFun : Fin n → Fin n := fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose
  have hτ_spec : ∀ j : Fin n, (ω u).succAbove (τFun j) = ω (u.succAbove j) :=
    fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose_spec
  have hτ_inj : Function.Injective τFun := fun j₁ j₂ h ↦ by
    have h1 : ω (u.succAbove j₁) = ω (u.succAbove j₂) := by rw [← hτ_spec j₁, ← hτ_spec j₂, h]
    exact Fin.succAbove_right_injective (ω.injective h1)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_eq : τ = std (fun j : Fin n ↦ ω (u.succAbove j)) := by
    apply eq_std_of_lt_iff (ω.injective.comp Fin.succAbove_right_injective)
    intro a b
    change τFun a < τFun b ↔ ω (u.succAbove a) < ω (u.succAbove b)
    rw [← hτ_spec a, ← hτ_spec b, Fin.succAbove_lt_succAbove_iff]
  rw [← hτ_eq, ← insertShift_succAbove u p i, onePointRep_apply_shift, ← hτ_spec i,
    insertShift_succAbove]
  rfl

/-- Apply a list of one-point replacements left-to-right to a permutation `ω`. -/
def applyRepSeq {m : ℕ} (ω : Equiv.Perm (Fin m)) (S : List (Fin m × Fin m × Fin m)) :
    Equiv.Perm (Fin m) :=
  S.foldl (fun τ op ↦ onePointRep op.1 op.2.1 op.2.2 τ) ω

@[simp]
lemma applyRepSeq_nil {m : ℕ} (ω : Equiv.Perm (Fin m)) :
    applyRepSeq ω [] = ω := rfl

@[simp]
lemma applyRepSeq_cons {m : ℕ} (ω : Equiv.Perm (Fin m)) (op : Fin m × Fin m × Fin m)
    (S : List (Fin m × Fin m × Fin m)) :
    applyRepSeq ω (op :: S) = applyRepSeq (onePointRep op.1 op.2.1 op.2.2 ω) S := rfl

lemma applyRepSeq_append {m : ℕ} (ω : Equiv.Perm (Fin m))
    (S₁ S₂ : List (Fin m × Fin m × Fin m)) :
    applyRepSeq ω (S₁ ++ S₂) = applyRepSeq (applyRepSeq ω S₁) S₂ :=
  List.foldl_append

private lemma exists_surviving_two_order_of_repSeq {m : ℕ} (π : Equiv.Perm (Fin m))
    (S : List (Fin m × Fin m × Fin m)) :
    ∃ (I : Finset (Fin m)) (f : Fin m → Fin m),
      m ≤ I.card + S.length ∧
      (∀ i ∈ I, ∀ j ∈ I, i < j ↔ f i < f j) ∧
      (∀ i ∈ I, ∀ j ∈ I, π i < π j ↔ applyRepSeq π S (f i) < applyRepSeq π S (f j)) := by
  induction S using List.reverseRecOn with
  | nil =>
    exact ⟨Finset.univ, id, by simp, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | append_singleton S op ih =>
    obtain ⟨I, f, hcard, hpos, hval⟩ := ih
    let ω := applyRepSeq π S
    let I' : Finset (Fin m) := I.filter fun i ↦ f i ≠ op.1
    let f' : Fin m → Fin m := fun i ↦ insertShift op.1 op.2.1 (f i)
    have hf_inj : Set.InjOn f (I : Set (Fin m)) := by
      intro i hi j hj hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_irrefl _) (hEq ▸ (hpos i hi j hj).mp hlt)
      · exact (lt_irrefl _) (hEq ▸ (hpos j hj i hi).mp hgt)
    have hI_le : I.card ≤ I'.card + 1 := by
      have hbad : (I.filter fun i ↦ f i = op.1).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        exact hf_inj ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
      have hpart := Finset.card_filter_add_card_filter_not (s := I)
        (p := fun i ↦ f i = op.1)
      change (I.filter fun i ↦ f i = op.1).card + I'.card = I.card at hpart
      omega
    refine ⟨I', f', by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
    · intro i hi j hj
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      rw [hpos i hi'.1 j hj'.1]
      exact (insertShift_lt_iff hi'.2 hj'.2).symm
    · intro i hi j hj
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      rw [applyRepSeq_append, applyRepSeq_cons, applyRepSeq_nil]
      change π i < π j ↔
        onePointRep op.1 op.2.1 op.2.2 ω (insertShift op.1 op.2.1 (f i)) <
        onePointRep op.1 op.2.1 op.2.2 ω (insertShift op.1 op.2.1 (f j))
      rw [onePointRep_apply_shift, onePointRep_apply_shift]
      have hwi : ω (f i) ≠ ω op.1 := fun h ↦ hi'.2 (ω.injective h)
      have hwj : ω (f j) ≠ ω op.1 := fun h ↦ hj'.2 (ω.injective h)
      rw [insertShift_lt_iff hwi hwj]
      exact hval i hi'.1 j hj'.1

/-- Every replacement sequence from `π` to `σ` has length at least $d_{\mathrm{P}}(\pi, \sigma)$. -/
theorem permPatternDist_applyRepSeq_le {m : ℕ} (π : Equiv.Perm (Fin m))
    (S : List (Fin m × Fin m × Fin m)) :
    permPatternDist π (applyRepSeq π S) ≤ S.length := by
  let σ := applyRepSeq π S
  obtain ⟨I, f, hcard, hpos, hval⟩ := exists_surviving_two_order_of_repSeq π S
  have hf_inj : Set.InjOn f (I : Set (Fin m)) := by
    intro i hi j hj hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (lt_irrefl _) (hEq ▸ (hpos i hi j hj).mp hlt)
    · exact (lt_irrefl _) (hEq ▸ (hpos j hj i hi).mp hgt)
  let J : Finset (Fin m) := I.image f
  have hJ : J.card = I.card := Finset.card_image_of_injOn hf_inj
  let g : Fin I.card → Fin m := fun k ↦ f (I.orderEmbOfFin rfl k)
  have hg_mono : StrictMono g := fun a b hab ↦
    (hpos _ (I.orderEmbOfFin_mem rfl a) _ (I.orderEmbOfFin_mem rfl b)).mp
      ((I.orderEmbOfFin rfl).strictMono hab)
  have hg_eq : OrderEmbedding.ofStrictMono g hg_mono = J.orderEmbOfFin hJ :=
    Finset.orderEmbOfFin_unique' hJ fun k ↦ Finset.mem_image_of_mem f (I.orderEmbOfFin_mem rfl k)
  have hpat : HasCommonPattern π σ I.card := by
    refine ⟨I, J, rfl, hJ, ?_⟩
    have hinjI : Function.Injective (fun k : Fin I.card ↦ π (I.orderEmbOfFin rfl k)) :=
      π.injective.comp (I.orderEmbOfFin rfl).injective
    have hlt₁ : ∀ a b : Fin I.card,
        (finCongr (rfl : I.card = I.card)).permCongr (std (subseq π I)) a <
        (finCongr (rfl : I.card = I.card)).permCongr (std (subseq π I)) b ↔
        π (I.orderEmbOfFin rfl a) < π (I.orderEmbOfFin rfl b) := fun a b ↦ by
      change std (subseq π I) a < std (subseq π I) b ↔ _
      exact std_lt_iff_of_injective (subseq_injective π.injective I) a b
    have hlt₂ : ∀ a b : Fin I.card,
        (finCongr hJ).permCongr (std (subseq σ J)) a <
        (finCongr hJ).permCongr (std (subseq σ J)) b ↔
        π (I.orderEmbOfFin rfl a) < π (I.orderEmbOfFin rfl b) := fun a b ↦ by
      change std (subseq σ J) ((finCongr hJ).symm a) < std (subseq σ J) ((finCongr hJ).symm b) ↔ _
      rw [std_lt_iff_of_injective (subseq_injective σ.injective J)]
      simp only [subseq_apply]
      rw [orderEmbOfFin_cast_pid J rfl hJ _ a rfl, orderEmbOfFin_cast_pid J rfl hJ _ b rfl,
        ← hg_eq]
      exact (hval _ (I.orderEmbOfFin_mem rfl a) _ (I.orderEmbOfFin_mem rfl b)).symm
    exact (eq_std_of_lt_iff hinjI hlt₁).trans (eq_std_of_lt_iff hinjI hlt₂).symm
  have hle := le_permLPat_of_hasCommonPattern hpat
  dsimp only [σ] at hle
  rw [permPatternDist_def]
  omega

private lemma exists_repSeq_of_compl_card {m : ℕ} :
    ∀ (k : ℕ) (ω σ : Equiv.Perm (Fin m)) (I J : Finset (Fin m)) (φ : Fin m → Fin m),
      Iᶜ.card = k → Jᶜ.card = k →
      (∀ a ∈ I, φ a ∈ J) →
      (∀ a ∈ I, ∀ b ∈ I, a < b ↔ φ a < φ b) →
      (∀ a ∈ I, ∀ b ∈ I, ω a < ω b ↔ σ (φ a) < σ (φ b)) →
      ∃ S : List (Fin m × Fin m × Fin m), S.length = k ∧ applyRepSeq ω S = σ := by
  intro k
  induction k with
  | zero =>
    intro ω σ I J φ hIc _ _ hpos hval
    have hI : I = Finset.univ := by
      have h0 : Iᶜ = ∅ := Finset.card_eq_zero.mp hIc
      ext a; simp only [Finset.mem_univ, iff_true]
      by_contra ha; exact Finset.notMem_empty a (h0 ▸ Finset.mem_compl.mpr ha)
    have hφ_mono : StrictMono φ := fun a b hab ↦
      (hpos a (hI ▸ Finset.mem_univ _) b (hI ▸ Finset.mem_univ _)).mp hab
    let e : Fin m ≃o Fin m :=
      { toEquiv := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_mono.injective)
        map_rel_iff' := fun {a b} ↦ hφ_mono.le_iff_le }
    have he : e = OrderIso.refl (Fin m) := Subsingleton.elim _ _
    have hφ_id : ∀ a : Fin m, φ a = a := fun a ↦ congrArg (fun f : Fin m ≃o Fin m ↦ f a) he
    have hω_eq : ω = σ := by
      have h1 : ω = std (⇑σ) := eq_std_of_lt_iff σ.injective fun a b ↦ by
        have hv := hval a (hI ▸ Finset.mem_univ _) b (hI ▸ Finset.mem_univ _)
        rwa [hφ_id a, hφ_id b] at hv
      exact h1.trans (std_perm σ)
    exact ⟨[], rfl, hω_eq⟩
  | succ k ih =>
    intro ω σ I J φ hIc hJc hmaps hpos hval
    obtain ⟨u, huIc⟩ := Finset.card_pos.mp (by omega : 0 < Iᶜ.card)
    obtain ⟨y, hyJc⟩ := Finset.card_pos.mp (by omega : 0 < Jᶜ.card)
    have huI : u ∉ I := Finset.mem_compl.mp huIc
    have hyJ : y ∉ J := Finset.mem_compl.mp hyJc
    cases m with
    | zero => exact u.elim0
    | succ n =>
      let Bpos : Finset (Fin (n + 1)) := I.filter fun a ↦ φ a < y
      let Apos : Finset (Fin (n + 1)) := I.filter fun a ↦ y < φ a
      have hBpos_u : u ∉ Bpos := fun h ↦ huI (Finset.mem_filter.mp h).1
      have hApos_u : u ∉ Apos := fun h ↦ huI (Finset.mem_filter.mp h).1
      have hBApos : ∀ b ∈ Bpos, ∀ a ∈ Apos, b < a := fun b hb a ha ↦
        (hpos b (Finset.mem_filter.mp hb).1 a (Finset.mem_filter.mp ha).1).mpr
          (lt_trans (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
      obtain ⟨p, hBpos_p, hApos_p⟩ := exists_insertShift_gap u Bpos Apos hBpos_u hApos_u hBApos
      let Bval : Finset (Fin (n + 1)) := (I.filter fun a ↦ σ (φ a) < σ y).image ω
      let Aval : Finset (Fin (n + 1)) := (I.filter fun a ↦ σ y < σ (φ a)).image ω
      have hBval_u : ω u ∉ Bval := fun h ↦ by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h
        exact huI (ω.injective haeq ▸ (Finset.mem_filter.mp ha).1)
      have hAval_u : ω u ∉ Aval := fun h ↦ by
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h
        exact huI (ω.injective haeq ▸ (Finset.mem_filter.mp ha).1)
      have hBAval : ∀ b ∈ Bval, ∀ a ∈ Aval, b < a := fun b hb a ha ↦ by
        obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp ha
        exact (hval xb (Finset.mem_filter.mp hxb).1 xa (Finset.mem_filter.mp hxa).1).mpr
          (lt_trans (Finset.mem_filter.mp hxb).2 (Finset.mem_filter.mp hxa).2)
      obtain ⟨q, hBval_q, hAval_q⟩ := exists_insertShift_gap (ω u) Bval Aval hBval_u hAval_u hBAval
      let ω' : Equiv.Perm (Fin (n + 1)) := onePointRep u p q ω
      let I' : Finset (Fin (n + 1)) := insert p (I.image (insertShift u p))
      let J' : Finset (Fin (n + 1)) := insert y J
      let φ' : Fin (n + 1) → Fin (n + 1) := fun z ↦ if z = p then y else φ (insertShift p u z)
      have hp_not : p ∉ I.image (insertShift u p) := fun h ↦ by
        obtain ⟨a, haI, haeq⟩ := Finset.mem_image.mp h
        have hau : a = u := (insertShift u p).injective (haeq.trans (insertShift_self u p).symm)
        exact huI (hau ▸ haI)
      have hI'c : I'ᶜ.card = k := by
        have h1 : I'.card = I.card + 1 := by
          rw [Finset.card_insert_of_notMem hp_not,
            Finset.card_image_of_injective _ (insertShift u p).injective]
        have h2 : I.card + Iᶜ.card = n + 1 := by
          rw [Finset.card_compl, Fintype.card_fin]
          have := (Finset.card_le_univ I).trans_eq (Fintype.card_fin (n + 1))
          omega
        rw [Finset.card_compl, Fintype.card_fin, h1]; omega
      have hJ'c : J'ᶜ.card = k := by
        have h1 : J'.card = J.card + 1 := Finset.card_insert_of_notMem hyJ
        have h2 : J.card + Jᶜ.card = n + 1 := by
          rw [Finset.card_compl, Fintype.card_fin]
          have := (Finset.card_le_univ J).trans_eq (Fintype.card_fin (n + 1))
          omega
        rw [Finset.card_compl, Fintype.card_fin, h1]; omega
      have hφ'_shift : ∀ a ∈ I, insertShift u p a ≠ p ∧ φ' (insertShift u p a) = φ a := by
        intro a haI
        have hne : insertShift u p a ≠ p := fun h ↦
          huI (((insertShift u p).injective (h.trans (insertShift_self u p).symm)) ▸ haI)
        exact ⟨hne, by simp [φ', hne]⟩
      have hmaps' : ∀ z ∈ I', φ' z ∈ J' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzimg
        · simp [φ', J']
        · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hzimg
          rw [(hφ'_shift a haI).2]
          exact Finset.mem_insert_of_mem (hmaps a haI)
      have hpos' : ∀ z₁ ∈ I', ∀ z₂ ∈ I', z₁ < z₂ ↔ φ' z₁ < φ' z₂ := by
        intro z₁ hz₁ z₂ hz₂
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁img <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂img
        · simp
        · obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hz₂img
          rw [(hφ'_shift b hbI).2]; simp only [φ', ↓reduceIte]
          have hne : φ b ≠ y := fun h ↦ hyJ (h ▸ hmaps b hbI)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbB : b ∈ Bpos := Finset.mem_filter.mpr ⟨hbI, hlt⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hBpos_p b hbB)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans h hlt) (lt_irrefl _)⟩
          · have hbA : b ∈ Apos := Finset.mem_filter.mpr ⟨hbI, hgt⟩
            exact ⟨fun _ ↦ hgt, fun _ ↦ hApos_p b hbA⟩
        · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hz₁img
          rw [(hφ'_shift a haI).2]; simp only [φ', ↓reduceIte]
          have hne : φ a ≠ y := fun h ↦ hyJ (h ▸ hmaps a haI)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have haB : a ∈ Bpos := Finset.mem_filter.mpr ⟨haI, hlt⟩
            exact ⟨fun _ ↦ hlt, fun _ ↦ hBpos_p a haB⟩
          · have haA : a ∈ Apos := Finset.mem_filter.mpr ⟨haI, hgt⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hApos_p a haA)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans hgt h) (lt_irrefl _)⟩
        · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hz₁img
          obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hz₂img
          have hau : a ≠ u := fun h ↦ huI (h ▸ haI)
          have hbu : b ≠ u := fun h ↦ huI (h ▸ hbI)
          rw [(hφ'_shift a haI).2, (hφ'_shift b hbI).2, insertShift_lt_iff hau hbu]
          exact hpos a haI b hbI
      have hval' : ∀ z₁ ∈ I', ∀ z₂ ∈ I', ω' z₁ < ω' z₂ ↔ σ (φ' z₁) < σ (φ' z₂) := by
        intro z₁ hz₁ z₂ hz₂
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₁img <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂img
        · simp
        · obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hz₂img
          rw [(hφ'_shift b hbI).2]; simp only [φ', ↓reduceIte, ω',
            onePointRep_apply_self, onePointRep_apply_shift]
          have hne : σ (φ b) ≠ σ y := σ.injective.ne (fun h ↦ hyJ (h ▸ hmaps b hbI))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hbB : ω b ∈ Bval :=
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, hlt⟩, rfl⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hBval_q _ hbB)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans h hlt) (lt_irrefl _)⟩
          · have hbA : ω b ∈ Aval :=
              Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, hgt⟩, rfl⟩
            exact ⟨fun _ ↦ hgt, fun _ ↦ hAval_q _ hbA⟩
        · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hz₁img
          rw [(hφ'_shift a haI).2]; simp only [φ', ↓reduceIte, ω',
            onePointRep_apply_self, onePointRep_apply_shift]
          have hne : σ (φ a) ≠ σ y := σ.injective.ne (fun h ↦ hyJ (h ▸ hmaps a haI))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have haB : ω a ∈ Bval :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haI, hlt⟩, rfl⟩
            exact ⟨fun _ ↦ hlt, fun _ ↦ hBval_q _ haB⟩
          · have haA : ω a ∈ Aval :=
              Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haI, hgt⟩, rfl⟩
            exact ⟨fun h ↦ absurd (lt_trans h (hAval_q _ haA)) (lt_irrefl _),
              fun h ↦ absurd (lt_trans hgt h) (lt_irrefl _)⟩
        · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hz₁img
          obtain ⟨b, hbI, rfl⟩ := Finset.mem_image.mp hz₂img
          rw [(hφ'_shift a haI).2, (hφ'_shift b hbI).2]
          simp only [ω', onePointRep_apply_shift]
          have hwa : ω a ≠ ω u := ω.injective.ne (fun h ↦ huI (h ▸ haI))
          have hwb : ω b ≠ ω u := ω.injective.ne (fun h ↦ huI (h ▸ hbI))
          rw [insertShift_lt_iff hwa hwb]
          exact hval a haI b hbI
      obtain ⟨S', hS'len, hS'eq⟩ := ih ω' σ I' J' φ' hI'c hJ'c hmaps' hpos' hval'
      exact ⟨(u, p, q) :: S', by simp [hS'len], by simpa [ω'] using hS'eq⟩

/-- **Replacement characterization** (`lem:replacement-characterization-app`): for all
$\pi, \sigma \in \mathcal{S}_m$, the minimum number of one-point replacements transforming $\pi$
into $\sigma$ equals $d_{\mathrm{P}}(\pi, \sigma)$. -/
theorem isLeast_repSeq_length_eq_permPatternDist {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    IsLeast { h : ℕ | ∃ S : List (Fin m × Fin m × Fin m), S.length = h ∧ applyRepSeq π S = σ }
      (permPatternDist π σ) := by
  constructor
  · obtain ⟨I, J, hI, hJ, heq⟩ := hasCommonPattern_permLPat π σ
    let φ : Fin m → Fin m := fun a ↦
      if ha : a ∈ I then J.orderEmbOfFin hJ ((I.orderIsoOfFin hI).symm ⟨a, ha⟩) else a
    have hIc : Iᶜ.card = permPatternDist π σ := by
      rw [Finset.card_compl, Fintype.card_fin, hI, permPatternDist_def]
    have hJc : Jᶜ.card = permPatternDist π σ := by
      rw [Finset.card_compl, Fintype.card_fin, hJ, permPatternDist_def]
    have hmaps : ∀ a ∈ I, φ a ∈ J := fun a ha ↦ by
      simp only [φ, ha, ↓reduceDIte]
      exact J.orderEmbOfFin_mem hJ _
    have hpos : ∀ a ∈ I, ∀ b ∈ I, a < b ↔ φ a < φ b := fun a ha b hb ↦ by
      simp only [φ, ha, hb, ↓reduceDIte, OrderEmbedding.lt_iff_lt, OrderIso.lt_iff_lt]
      rfl
    have hval : ∀ a ∈ I, ∀ b ∈ I, π a < π b ↔ σ (φ a) < σ (φ b) := fun a ha b hb ↦ by
      simp only [φ, ha, hb, ↓reduceDIte]
      let ka : Fin (permLPat π σ) := (I.orderIsoOfFin hI).symm ⟨a, ha⟩
      let kb : Fin (permLPat π σ) := (I.orderIsoOfFin hI).symm ⟨b, hb⟩
      have hka : I.orderEmbOfFin hI ka = a :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨a, ha⟩)
      have hkb : I.orderEmbOfFin hI kb = b :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨b, hb⟩)
      have h1 : (finCongr hI).permCongr (std (subseq π I)) ka <
          (finCongr hI).permCongr (std (subseq π I)) kb ↔ π a < π b := by
        change std (subseq π I) ((finCongr hI).symm ka) <
          std (subseq π I) ((finCongr hI).symm kb) ↔ _
        rw [std_lt_iff_of_injective (subseq_injective π.injective I)]
        simp only [subseq_apply]
        rw [orderEmbOfFin_cast_pid I rfl hI _ ka rfl, orderEmbOfFin_cast_pid I rfl hI _ kb rfl,
          hka, hkb]
      have h2 : (finCongr hJ).permCongr (std (subseq σ J)) ka <
          (finCongr hJ).permCongr (std (subseq σ J)) kb ↔
          σ (J.orderEmbOfFin hJ ka) < σ (J.orderEmbOfFin hJ kb) := by
        change std (subseq σ J) ((finCongr hJ).symm ka) <
          std (subseq σ J) ((finCongr hJ).symm kb) ↔ _
        rw [std_lt_iff_of_injective (subseq_injective σ.injective J)]
        simp only [subseq_apply]
        rw [orderEmbOfFin_cast_pid J rfl hJ _ ka rfl, orderEmbOfFin_cast_pid J rfl hJ _ kb rfl]
      rw [← h1, heq, h2]
    exact exists_repSeq_of_compl_card (permPatternDist π σ) π σ I J φ hIc hJc hmaps hpos hval
  · rintro h ⟨S, rfl, rfl⟩
    exact permPatternDist_applyRepSeq_le π S

/-! ### 3. Labeled-Point Tracking and Close-Endpoint Replacement Sequences -/

/-- Bookkeeping label for points tracked through a length-`h` replacement sequence:
`Sum.inl i` is original point $o_i$, and `Sum.inr k` is fresh point $f_k$ inserted at step `k`. -/
abbrev PointLabel (m h : ℕ) : Type := Fin m ⊕ Fin h

/-- Permutation trajectory `ω_0, ..., ω_h` of a length-`h` replacement sequence `S` from `π`. -/
def repPerm {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m × Fin m) :
    Fin (h + 1) → Equiv.Perm (Fin m) :=
  Fin.induction π (fun k ω ↦ onePointRep (S k).1 (S k).2.1 (S k).2.2 ω)

lemma repPerm_zero {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m × Fin m) :
    repPerm π S 0 = π := rfl

lemma repPerm_succ {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m × Fin m)
    (k : Fin h) :
    repPerm π S k.succ = onePointRep (S k).1 (S k).2.1 (S k).2.2 (repPerm π S k.castSucc) :=
  Fin.induction_succ _ _ k

lemma repPerm_last {m h : ℕ} (π : Equiv.Perm (Fin m)) (S : Fin h → Fin m × Fin m × Fin m) :
    repPerm π S (Fin.last h) = applyRepSeq π (List.ofFn S) := by
  induction h generalizing π with
  | zero => simp [repPerm_zero]
  | succ h ih =>
    rw [List.ofFn_succ, applyRepSeq_cons]
    let S' : Fin h → Fin m × Fin m × Fin m := fun i ↦ S i.succ
    have hshift : ∀ t : Fin (h + 1),
        repPerm π S t.succ = repPerm (onePointRep (S 0).1 (S 0).2.1 (S 0).2.2 π) S' t := by
      intro t
      induction t using Fin.induction with
      | zero => exact repPerm_succ π S 0
      | succ k ihk =>
        rw [repPerm_succ π S k.succ, repPerm_succ _ S' k]
        exact congrArg (onePointRep (S k.succ).1 (S k.succ).2.1 (S k.succ).2.2) ihk
    exact (hshift (Fin.last h)).trans (ih _ S')

/-- Label occupying each position `x : Fin m` after `t` steps of replacement sequence `S`. -/
def repLabel {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) :
    Fin (h + 1) → Fin m → PointLabel m h :=
  Fin.induction Sum.inl fun k L x ↦
    if x = (S k).2.1 then Sum.inr k else L (insertShift (S k).2.1 (S k).1 x)

lemma repLabel_zero {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) (x : Fin m) :
    repLabel S 0 x = Sum.inl x := rfl

lemma repLabel_succ {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) (k : Fin h) (x : Fin m) :
    repLabel S k.succ x =
      if x = (S k).2.1 then Sum.inr k
      else repLabel S k.castSucc (insertShift (S k).2.1 (S k).1 x) := by
  have h1 : repLabel S k.succ = fun y ↦
      if y = (S k).2.1 then Sum.inr k
      else repLabel S k.castSucc (insertShift (S k).2.1 (S k).1 y) :=
    Fin.induction_succ (motive := fun _ ↦ Fin m → PointLabel m h) Sum.inl _ k
  exact congrFun h1 x

@[simp]
lemma repLabel_succ_self {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) (k : Fin h) :
    repLabel S k.succ (S k).2.1 = Sum.inr k := by
  simp [repLabel_succ]

lemma repLabel_succ_shift {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) (k : Fin h) {y : Fin m}
    (hy : y ≠ (S k).1) :
    repLabel S k.succ (insertShift (S k).1 (S k).2.1 y) = repLabel S k.castSucc y := by
  have hne : insertShift (S k).1 (S k).2.1 y ≠ (S k).2.1 := fun h ↦
    hy ((insertShift (S k).1 (S k).2.1).injective (h.trans (insertShift_self _ _).symm))
  simp [repLabel_succ, hne]

/-- Label deleted at step `k` of replacement sequence `S` ($\chi_k(\mathcal{S})$). -/
def delLabel {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) (k : Fin h) : PointLabel m h :=
  repLabel S k.castSucc (S k).1

/-- Set of original points $R(\mathcal{S}) \subseteq [m]$ deleted during `S`. -/
def origDeleted {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ ∃ k : Fin h, delLabel S k = Sum.inl i

private lemma repLabel_inr_lt {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) :
    ∀ (t : Fin (h + 1)) (x : Fin m) (j : Fin h), repLabel S t x = Sum.inr j → j.val < t.val := by
  intro t
  induction t using Fin.induction with
  | zero => intro x j h; simp [repLabel_zero] at h
  | succ k ih =>
    intro x j h
    rw [repLabel_succ] at h
    split_ifs at h with hxp
    · have hkj : k = j := Sum.inr.inj h
      subst hkj; simp
    · have hlt := ih _ j h
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt ⊢
      omega

private lemma repLabel_injective {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) :
    ∀ t : Fin (h + 1), Function.Injective (repLabel S t) := by
  intro t
  induction t using Fin.induction with
  | zero => exact Sum.inl_injective
  | succ k ih =>
    intro x₁ x₂ hEq
    rw [repLabel_succ, repLabel_succ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd (repLabel_inr_lt S k.castSucc _ k hEq.symm) (by simp)
    · exact absurd (repLabel_inr_lt S k.castSucc _ k hEq) (by simp)
    · exact (insertShift (S k).2.1 (S k).1).injective (ih hEq)

private lemma repLabel_ne_delLabel_of_lt {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m)
    (k : Fin h) :
    ∀ (t : Fin (h + 1)), k.val < t.val → ∀ x : Fin m, repLabel S t x ≠ delLabel S k := by
  intro t
  induction t using Fin.induction with
  | zero => intro h0; simp only [Fin.val_zero] at h0; omega
  | succ j ih =>
    intro hkj x hEq
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkj) with hjk | hkj_lt
    · have hkj_eq : j = k := Fin.ext hjk.symm
      subst hkj_eq
      rw [repLabel_succ] at hEq
      split_ifs at hEq with hxp
      · exact absurd (repLabel_inr_lt S j.castSucc (S j).1 j hEq.symm) (by simp)
      · have heq_u := repLabel_injective S j.castSucc hEq
        have hxp' : x = (S j).2.1 :=
          (insertShift (S j).2.1 (S j).1).injective (heq_u.trans (insertShift_self _ _).symm)
        exact hxp hxp'
    · rw [repLabel_succ] at hEq
      split_ifs at hEq with hxp
      · have hlt := repLabel_inr_lt S k.castSucc (S k).1 j hEq.symm
        simp only [Fin.val_castSucc] at hlt
        omega
      · exact ih (by simp only [Fin.val_castSucc]; omega) _ hEq

/-- Simulation reconstruction: the deleted-label history `delLabel S` and the insertion-rank pairs
`(p_k, q_k)` uniquely determine `S`. -/
lemma repSeq_eq_of_delLabel_eq {m h : ℕ} {S₁ S₂ : Fin h → Fin m × Fin m × Fin m}
    (hdel : ∀ k : Fin h, delLabel S₁ k = delLabel S₂ k)
    (hpq : ∀ k : Fin h, (S₁ k).2 = (S₂ k).2) : S₁ = S₂ := by
  have hL : ∀ t : Fin (h + 1), repLabel S₁ t = repLabel S₂ t := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hu : (S₁ k).1 = (S₂ k).1 := by
        have hd := hdel k
        simp only [delLabel, ih] at hd
        exact repLabel_injective S₂ k.castSucc hd
      have hp : (S₁ k).2.1 = (S₂ k).2.1 := congrArg Prod.fst (hpq k)
      funext x
      rw [repLabel_succ, repLabel_succ, ih, hu, hp]
  funext k
  have hu : (S₁ k).1 = (S₂ k).1 := by
    have hd := hdel k
    simp only [delLabel, hL k.castSucc] at hd
    exact repLabel_injective S₂ k.castSucc hd
  exact Prod.ext hu (hpq k)

/-- The number of endpoint positions holding fresh labels equals `|R(S)|`. -/
private lemma card_freshPos_eq_card_origDeleted {m h : ℕ} (S : Fin h → Fin m × Fin m × Fin m) :
    (Finset.univ.filter fun x : Fin m ↦
      ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k).card = (origDeleted S).card := by
  let Fpos := Finset.univ.filter fun x : Fin m ↦
    ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k
  let Opos := Finset.univ.filter fun x : Fin m ↦
    ∃ i : Fin m, repLabel S (Fin.last h) x = Sum.inl i
  have hpart : Fpos.card + Opos.card = m := by
    have hcompl : Opos = Finset.univ.filter fun x : Fin m ↦
        ¬ (∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k) := by
      ext x
      simp only [Opos, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hlbl : repLabel S (Fin.last h) x with
      | inl i => simp
      | inr k => simp
    rw [hcompl]
    simpa [Fpos] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m)))
      (p := fun x : Fin m ↦ ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k)
  have hsurv : ∀ i : Fin m, i ∉ origDeleted S →
      ∀ t : Fin (h + 1), ∃ x : Fin m, repLabel S t x = Sum.inl i := by
    intro i hi t
    induction t using Fin.induction with
    | zero => exact ⟨i, rfl⟩
    | succ k ih =>
      obtain ⟨x, hx⟩ := ih
      have hne : x ≠ (S k).1 := fun hEq ↦ by
        apply hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨k, by rw [delLabel, ← hEq, hx]⟩⟩
      exact ⟨insertShift (S k).1 (S k).2.1 x, by rw [repLabel_succ_shift S k hne, hx]⟩
  have hOpos_card : Opos.card = (origDeleted S)ᶜ.card := by
    refine Finset.card_bij
      (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose) ?_ ?_ ?_
    · intro x hx
      have hspec : repLabel S (Fin.last h) x = Sum.inl ((Finset.mem_filter.mp hx).2).choose :=
        ((Finset.mem_filter.mp hx).2).choose_spec
      refine Finset.mem_compl.mpr fun hdel ↦ ?_
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hdel).2
      exact repLabel_ne_delLabel_of_lt S k (Fin.last h) (by simp [k.isLt]) x (hspec.trans hk.symm)
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := ((Finset.mem_filter.mp hx₁).2).choose_spec
      have h2 := ((Finset.mem_filter.mp hx₂).2).choose_spec
      exact repLabel_injective S (Fin.last h) (h1.trans (by rw [hEq, ← h2]))
    · intro i hi
      obtain ⟨x, hx⟩ := hsurv i (Finset.mem_compl.mp hi) (Fin.last h)
      have hxO : x ∈ Opos := Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨i, hx⟩⟩
      refine ⟨x, hxO, ?_⟩
      exact Sum.inl.inj (((Finset.mem_filter.mp hxO).2).choose_spec.symm.trans hx)
  have hOc : (origDeleted S)ᶜ.card = m - (origDeleted S).card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsle : (origDeleted S).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  dsimp only [Fpos] at hpart
  omega

/-- Each surviving fresh point $f_k$ has both position rank and value rank drift by at most `h`
between birth at step `k` and the endpoint `Fin.last h`. -/
lemma abs_sub_repPerm_fresh_le {m h : ℕ} (π : Equiv.Perm (Fin m))
    (S : Fin h → Fin m × Fin m × Fin m) (k : Fin h) (x : Fin m)
    (hx : repLabel S (Fin.last h) x = Sum.inr k) :
    |(x.val : ℤ) - ((S k).2.1.val : ℤ)| ≤ (h : ℤ) ∧
      |((repPerm π S (Fin.last h) x).val : ℤ) - ((S k).2.2.val : ℤ)| ≤ (h : ℤ) := by
  have haux : ∀ (t : Fin (h + 1)), k.val + 1 ≤ t.val → ∀ y : Fin m,
      repLabel S t y = Sum.inr k →
      |(y.val : ℤ) - ((S k).2.1.val : ℤ)| ≤ (t.val : ℤ) - ((k.val + 1 : ℕ) : ℤ) ∧
      |((repPerm π S t y).val : ℤ) - ((S k).2.2.val : ℤ)| ≤
        (t.val : ℤ) - ((k.val + 1 : ℕ) : ℤ) := by
    intro t
    induction t using Fin.induction with
    | zero => intro h0; simp only [Fin.val_zero] at h0; omega
    | succ j ih =>
      intro hkj y hy
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hkj) with hjk | hkj_lt
      · have hkj_eq : j = k := Fin.ext hjk.symm
        subst hkj_eq
        have hyp : y = (S j).2.1 := by
          by_contra hne
          simp only [repLabel_succ, hne, ↓reduceIte] at hy
          exact absurd (repLabel_inr_lt S j.castSucc _ j hy) (by simp)
        subst hyp
        rw [repPerm_succ, onePointRep_apply_self]
        simp only [sub_self, abs_zero, Fin.val_succ]
        constructor <;> omega
      · have hne_kj : j ≠ k := fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hkj_lt)
        have hyp : y ≠ (S j).2.1 := by
          intro hEq
          rw [hEq, repLabel_succ_self] at hy
          exact hne_kj (Sum.inr.inj hy)
        simp only [repLabel_succ, hyp, ↓reduceIte] at hy
        let yprev : Fin m := insertShift (S j).2.1 (S j).1 y
        have hyprev_ne : yprev ≠ (S j).1 := fun h ↦
          hyp ((insertShift (S j).2.1 (S j).1).injective (h.trans (insertShift_self _ _).symm))
        have hy_eq : y = insertShift (S j).1 (S j).2.1 yprev := by
          simp [yprev]
        have hprev := ih (by simp only [Fin.val_castSucc]; omega) yprev hy
        have hstep_pos := abs_sub_insertShift_le_one (b := (S j).2.1) hyprev_ne
        rw [← hy_eq] at hstep_pos
        have hval_ne : repPerm π S j.castSucc yprev ≠ repPerm π S j.castSucc (S j).1 :=
          (repPerm π S j.castSucc).injective.ne hyprev_ne
        have hstep_val := abs_sub_insertShift_le_one (b := (S j).2.2) hval_ne
        have hval_eq : repPerm π S j.succ y =
            insertShift (repPerm π S j.castSucc (S j).1) (S j).2.2
              (repPerm π S j.castSucc yprev) := by
          rw [repPerm_succ, hy_eq, onePointRep_apply_shift]
        rw [← hval_eq] at hstep_val
        have htri_pos := abs_add_le
          ((y.val : ℤ) - (yprev.val : ℤ)) ((yprev.val : ℤ) - ((S k).2.1.val : ℤ))
        have htri_val := abs_add_le
          (((repPerm π S j.succ y).val : ℤ) - ((repPerm π S j.castSucc yprev).val : ℤ))
          (((repPerm π S j.castSucc yprev).val : ℤ) - ((S k).2.2.val : ℤ))
        simp only [sub_add_sub_cancel] at htri_pos htri_val
        simp only [Fin.val_succ, Fin.val_castSucc] at hprev ⊢
        push_cast at hprev ⊢
        exact ⟨by linarith, by linarith⟩
  have hfinal := haux (Fin.last h) (by simp only [Fin.val_last]; omega) x hx
  simp only [Fin.val_last] at hfinal
  exact ⟨by omega, by omega⟩

private lemma apply_orderEmbOfFin_eq_image_orderEmbOfFin {m s : ℕ} (π : Equiv.Perm (Fin m))
    (C : Finset (Fin m)) (hC : C.card = s) (idx : Fin s) :
    π (C.orderEmbOfFin hC idx) =
      (C.image π).orderEmbOfFin ((Finset.card_image_of_injective C π.injective).trans hC)
        ((finCongr hC).permCongr (std (subseq π C)) idx) := by
  let V := C.image π
  have hV : V.card = s := (Finset.card_image_of_injective C π.injective).trans hC
  let p : Equiv.Perm (Fin s) := (finCongr hC).permCongr (std (subseq π C))
  let f : Fin s → Fin m := fun j ↦ π (C.orderEmbOfFin hC (p.symm j))
  have hf_mem : ∀ j : Fin s, f j ∈ V := fun j ↦
    Finset.mem_image_of_mem π (C.orderEmbOfFin_mem hC (p.symm j))
  have hp_lt : ∀ a b : Fin s,
      p a < p b ↔ π (C.orderEmbOfFin hC a) < π (C.orderEmbOfFin hC b) := fun a b ↦ by
    change std (subseq π C) ((finCongr hC).symm a) < std (subseq π C) ((finCongr hC).symm b) ↔ _
    rw [std_lt_iff_of_injective (subseq_injective π.injective C)]
    simp only [subseq_apply]
    rw [orderEmbOfFin_cast_pid C rfl hC _ a rfl, orderEmbOfFin_cast_pid C rfl hC _ b rfl]
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦ by
    dsimp only [f]
    rw [← hp_lt]
    simpa only [Equiv.apply_symm_apply] using hj
  have hf_eq : OrderEmbedding.ofStrictMono f hf_mono = V.orderEmbOfFin hV :=
    Finset.orderEmbOfFin_unique' hV hf_mem
  have h : f (p idx) = V.orderEmbOfFin hV (p idx) :=
    congrArg (fun e : Fin s ↪o Fin m ↦ e (p idx)) hf_eq
  simpa only [f, Equiv.symm_apply_apply] using h

/-- Close-endpoint length-`h` replacement sequences $\mathcal{R}_h(\pi, t)$ whose endpoint
satisfies $d_{\mathrm{P}}(\pi, \pi \circ \mathcal{S}) \le t$. -/
noncomputable def closeRepSeqs (m t h : ℕ) (π : Equiv.Perm (Fin m)) :
    Finset (Fin h → Fin m × Fin m × Fin m) :=
  @Finset.filter _ (fun S ↦ permPatternDist π (applyRepSeq π (List.ofFn S)) ≤ t)
    (Classical.decPred _) Finset.univ

lemma mem_closeRepSeqs_iff {m t h : ℕ} {π : Equiv.Perm (Fin m)}
    {S : Fin h → Fin m × Fin m × Fin m} :
    S ∈ closeRepSeqs m t h π ↔ permPatternDist π (applyRepSeq π (List.ofFn S)) ≤ t := by
  simp [closeRepSeqs]

/-- **Close-endpoint replacement sequences** (`lem:close-endpoint-app`): for fixed `t`, uniformly
over $m \ge 1$, $\pi \in \mathcal{S}_m$, and $h \le 2t$,
$|\mathcal{R}_h(\pi, t)| \le C_t m^{t + 2h}$. -/
theorem card_closeRepSeqs_le (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (m h : ℕ), 1 ≤ m → ∀ (π : Equiv.Perm (Fin m)), h ≤ 2 * t →
      (closeRepSeqs m t h π).card ≤ C * m ^ (t + 2 * h) := by
  let B : ℕ := (4 * t + 1) ^ (2 * t) * 2 ^ (2 * t) * (6 * t + 1) ^ (4 * t)
  refine ⟨(2 * t + 1) * B, Nat.mul_pos (by omega) (by positivity), fun m h hm π hh ↦ ?_⟩
  classical
  let E : ℕ → Finset (Fin h → Fin m × Fin m × Fin m) := fun s ↦
    (closeRepSeqs m t h π).filter fun S ↦ (origDeleted S).card = s
  have hcov : closeRepSeqs m t h π ⊆ (Finset.range (h + 1)).biUnion E := by
    intro S hS
    have hcard_le : (origDeleted S).card ≤ h := by
      let encO : origDeleted S → Fin h := fun i ↦ ((Finset.mem_filter.mp i.2).2).choose
      have hinjO : Function.Injective encO := fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq ↦ by
        apply Subtype.ext; dsimp only
        have h1 := ((Finset.mem_filter.mp hi₁).2).choose_spec
        have h2 := ((Finset.mem_filter.mp hi₂).2).choose_spec
        dsimp only [encO] at hEq
        rw [hEq] at h1
        exact Sum.inl.inj (h1.symm.trans h2)
      calc (origDeleted S).card = Fintype.card (origDeleted S) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (Fin h) := Fintype.card_le_of_injective encO hinjO
        _ = h := Fintype.card_fin h
    exact Finset.mem_biUnion.mpr ⟨(origDeleted S).card, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
  let decodeDel : {s : ℕ} → (Fin s → Fin m) → (Fin h → Fin s ⊕ Fin h) → Fin h → PointLabel m h :=
    fun Rvec χ k ↦ match χ k with
      | Sum.inl i => Sum.inl (Rvec i)
      | Sum.inr j => Sum.inr j
  have hEach : ∀ s ∈ Finset.range (h + 1), (E s).card ≤ B * m ^ (t + 2 * h) := by
    intro s hs_mem
    have hs_le_h : s ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem)
    have hsh_le : (s + h) ^ h ≤ (4 * t + 1) ^ (2 * t) := by
      calc (s + h) ^ h ≤ (4 * t + 1) ^ h := Nat.pow_le_pow_left (by omega) h
        _ ≤ (4 * t + 1) ^ (2 * t) := Nat.pow_le_pow_right (by omega) hh
    have hmk_del : ∀ (S : Fin h → Fin m × Fin m × Fin m) (hcard : (origDeleted S).card = s),
        let Rvec : Fin s → Fin m := fun i ↦ (origDeleted S).orderEmbOfFin hcard i
        let χ : Fin h → Fin s ⊕ Fin h := fun k ↦
          match hdl : delLabel S k with
          | Sum.inl a =>
            Sum.inl (((origDeleted S).orderIsoOfFin hcard).symm
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨k, hdl⟩⟩⟩)
          | Sum.inr j => Sum.inr j
        ∀ k : Fin h, decodeDel Rvec χ k = delLabel S k := by
      intro S hcard Rvec χ k
      dsimp only [decodeDel, χ]
      split
      · rename_i i hi
        split at hi
        · rename_i a hdl
          have hia : ((origDeleted S).orderIsoOfFin hcard).symm
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨k, hdl⟩⟩⟩ = i := Sum.inl.inj hi
          rw [hdl, ← hia]
          exact congrArg Sum.inl (congrArg Subtype.val
            (((origDeleted S).orderIsoOfFin hcard).apply_symm_apply _))
        · cases hi
      · rename_i j hj
        split at hj
        · cases hj
        · rename_i j' hdl
          rw [hdl, Sum.inr.inj hj]
    by_cases hst : s ≤ t
    · let Code := (Fin s → Fin m) × (Fin h → Fin s ⊕ Fin h) × (Fin h → Fin m × Fin m)
      let enc : E s → Code := fun S ↦
        have hcard : (origDeleted S.1).card = s := (Finset.mem_filter.mp S.2).2
        (fun i ↦ (origDeleted S.1).orderEmbOfFin hcard i,
         fun k ↦ match hdl : delLabel S.1 k with
           | Sum.inl a =>
             Sum.inl (((origDeleted S.1).orderIsoOfFin hcard).symm
               ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨k, hdl⟩⟩⟩)
           | Sum.inr j => Sum.inr j,
         fun k ↦ (S.1 k).2)
      have hinj : Function.Injective enc := by
        intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
        apply Subtype.ext
        have hc₁ : (origDeleted S₁).card = s := (Finset.mem_filter.mp hS₁).2
        have hc₂ : (origDeleted S₂).card = s := (Finset.mem_filter.mp hS₂).2
        have hdel : ∀ k : Fin h, delLabel S₁ k = delLabel S₂ k := fun k ↦ by
          rw [← hmk_del S₁ hc₁ k, ← hmk_del S₂ hc₂ k]
          exact congrArg (fun c : Code ↦ decodeDel c.1 c.2.1 k) hEq
        have hpq : ∀ k : Fin h, (S₁ k).2 = (S₂ k).2 := fun k ↦
          congrFun (congrArg (fun c : Code ↦ c.2.2) hEq) k
        exact repSeq_eq_of_delLabel_eq hdel hpq
      have hcard_E : (E s).card ≤ Fintype.card Code := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective enc hinj
      have hcard_Code : Fintype.card Code = (s + h) ^ h * m ^ (s + 2 * h) := by
        simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
        rw [mul_pow, pow_add, show 2 * h = h + h by omega, pow_add]
        ring
      have hm_pow : m ^ (s + 2 * h) ≤ m ^ (t + 2 * h) := Nat.pow_le_pow_right hm (by omega)
      have hB_ge : (4 * t + 1) ^ (2 * t) ≤ B := by
        dsimp only [B]; rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
      calc (E s).card ≤ (s + h) ^ h * m ^ (s + 2 * h) := hcard_Code ▸ hcard_E
        _ ≤ (4 * t + 1) ^ (2 * t) * m ^ (t + 2 * h) := Nat.mul_le_mul hsh_le hm_pow
        _ ≤ B * m ^ (t + 2 * h) := Nat.mul_le_mul_right _ hB_ge
    · push Not at hst
      let ℓ : ℕ := s - t
      let Code := (Fin s → Fin m) × (Fin h → Fin s ⊕ Fin h) ×
        { K : Finset (Fin h) // K.card = ℓ } × (Fin ℓ → Fin m) ×
        (Fin ℓ → Fin (6 * t + 1)) × (Fin ℓ → Fin (6 * t + 1)) ×
        (Fin (h - ℓ) → Fin m × Fin m)
      have hex_code : ∀ S ∈ E s, ∃ c : Code,
          (∀ k : Fin h, decodeDel c.1 c.2.1 k = delLabel S k) ∧
          (∀ k : Fin h,
            if hk : k ∈ c.2.2.1.1 then
              let j := (c.2.2.1.1.orderIsoOfFin c.2.2.1.2).symm ⟨k, hk⟩
              (S k).2.1.val + 3 * t = (c.2.2.2.1 j).val + (c.2.2.2.2.1 j).val ∧
              (S k).2.2.val + 3 * t = (π (c.2.2.2.1 j)).val + (c.2.2.2.2.2.1 j).val
            else
              (S k).2 = c.2.2.2.2.2.2
                ((c.2.2.1.1ᶜ.orderIsoOfFin
                  (by rw [Finset.card_compl, Fintype.card_fin, c.2.2.1.2])).symm
                  ⟨k, Finset.mem_compl.mpr hk⟩)) := by
        intro S hS
        have hS_close := (mem_closeRepSeqs_iff).mp (Finset.mem_filter.mp hS).1
        have hcardR : (origDeleted S).card = s := (Finset.mem_filter.mp hS).2
        have htm : t ≤ m := by
          have : s ≤ m :=
            hcardR ▸ (Finset.card_le_univ (origDeleted S)).trans_eq (Fintype.card_fin m)
          omega
        let τ := repPerm π S (Fin.last h)
        have hdist : permPatternDist π τ ≤ t := by simpa [τ, repPerm_last] using hS_close
        have hpat : HasCommonPattern π τ (m - t) := by
          rw [hasCommonPattern_iff_le_permLPat]
          rw [permPatternDist_def] at hdist
          omega
        obtain ⟨C₀, Ch, hC₀, hCh, heq_std⟩ := hpat
        let Fpos : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦
          ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k
        have hFpos_card : Fpos.card = s :=
          (card_freshPos_eq_card_origDeleted S).trans hcardR
        have hFC_ge : ℓ ≤ (Fpos ∩ Ch).card := by
          have hsub : Fpos ⊆ (Fpos ∩ Ch) ∪ Chᶜ := fun x hx ↦ by
            by_cases hxC : x ∈ Ch
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxC⟩)
            · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxC)
          have hChc : Chᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hCh]; omega
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [hFpos_card, hChc] at hle; omega
        obtain ⟨Psub, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hFC_ge
        let freshIdx : Fin m → Fin h := fun x ↦
          if hx : ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k then hx.choose
          else ⟨0, by omega⟩
        have hfresh_spec : ∀ x ∈ Psub, repLabel S (Fin.last h) x = Sum.inr (freshIdx x) := by
          intro x hx
          have hxF : ∃ k : Fin h, repLabel S (Fin.last h) x = Sum.inr k :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp (hPsub hx)).1).2
          simpa only [freshIdx, hxF, ↓reduceDIte] using hxF.choose_spec
        have hfresh_inj : Set.InjOn freshIdx (Psub : Set (Fin m)) := fun x₁ hx₁ x₂ hx₂ hEq ↦
          repLabel_injective S (Fin.last h)
            ((hfresh_spec x₁ hx₁).trans (by rw [hEq, ← hfresh_spec x₂ hx₂]))
        let K : Finset (Fin h) := Psub.image freshIdx
        have hKcard : K.card = ℓ := (Finset.card_image_of_injOn hfresh_inj).trans hPcard
        have hK_wit : ∀ k ∈ K, ∃ x ∈ Ch, repLabel S (Fin.last h) x = Sum.inr k := by
          intro k hk
          obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hk
          exact ⟨x, (Finset.mem_inter.mp (hPsub hxP)).2, hfresh_spec x hxP⟩
        let xOf : Fin ℓ → Fin m := fun j ↦
          (hK_wit (K.orderEmbOfFin hKcard j) (K.orderEmbOfFin_mem hKcard j)).choose
        have hxOf_Ch : ∀ j : Fin ℓ, xOf j ∈ Ch := fun j ↦
          ((hK_wit (K.orderEmbOfFin hKcard j) (K.orderEmbOfFin_mem hKcard j)).choose_spec).1
        have hxOf_lbl : ∀ j : Fin ℓ,
            repLabel S (Fin.last h) (xOf j) = Sum.inr (K.orderEmbOfFin hKcard j) := fun j ↦
          ((hK_wit (K.orderEmbOfFin hKcard j) (K.orderEmbOfFin_mem hKcard j)).choose_spec).2
        let aVec : Fin ℓ → Fin m := fun j ↦
          C₀.orderEmbOfFin hC₀ ((Ch.orderIsoOfFin hCh).symm ⟨xOf j, hxOf_Ch j⟩)
        have hbounds : ∀ j : Fin ℓ,
            |((S (K.orderEmbOfFin hKcard j)).2.1.val : ℤ) - ((aVec j).val : ℤ)| ≤ (3 * t : ℤ) ∧
            |((S (K.orderEmbOfFin hKcard j)).2.2.val : ℤ) - ((π (aVec j)).val : ℤ)| ≤
              (3 * t : ℤ) := by
          intro j
          let idx : Fin (m - t) := (Ch.orderIsoOfFin hCh).symm ⟨xOf j, hxOf_Ch j⟩
          have hx_eq : Ch.orderEmbOfFin hCh idx = xOf j :=
            congrArg Subtype.val ((Ch.orderIsoOfFin hCh).apply_symm_apply ⟨xOf j, hxOf_Ch j⟩)
          have hpos_core : |((aVec j).val : ℤ) - ((xOf j).val : ℤ)| ≤ (t : ℤ) := by
            rw [← hx_eq]
            exact abs_sub_orderEmbOfFin_le htm hC₀ hCh idx
          have hval_core : |((π (aVec j)).val : ℤ) - ((τ (xOf j)).val : ℤ)| ≤ (t : ℤ) := by
            let V₀ := C₀.image π
            let Vh := Ch.image τ
            have hV₀ : V₀.card = m - t :=
              (Finset.card_image_of_injective C₀ π.injective).trans hC₀
            have hVh : Vh.card = m - t :=
              (Finset.card_image_of_injective Ch τ.injective).trans hCh
            have hπa := apply_orderEmbOfFin_eq_image_orderEmbOfFin π C₀ hC₀ idx
            have hτx := apply_orderEmbOfFin_eq_image_orderEmbOfFin τ Ch hCh idx
            rw [hx_eq] at hτx
            dsimp only [aVec]
            rw [hπa, hτx, ← heq_std]
            exact abs_sub_orderEmbOfFin_le htm hV₀ hVh _
          have hdrift := abs_sub_repPerm_fresh_le π S (K.orderEmbOfFin hKcard j)
            (xOf j) (hxOf_lbl j)
          have htri_pos := abs_add_le
            (((S (K.orderEmbOfFin hKcard j)).2.1.val : ℤ) - ((xOf j).val : ℤ))
            (((xOf j).val : ℤ) - ((aVec j).val : ℤ))
          have htri_val := abs_add_le
            (((S (K.orderEmbOfFin hKcard j)).2.2.val : ℤ) - ((τ (xOf j)).val : ℤ))
            (((τ (xOf j)).val : ℤ) - ((π (aVec j)).val : ℤ))
          simp only [sub_add_sub_cancel] at htri_pos htri_val
          rw [abs_sub_comm] at hpos_core hval_core
          have hdp : |((S (K.orderEmbOfFin hKcard j)).2.1.val : ℤ) - ((xOf j).val : ℤ)| ≤
              (h : ℤ) := by
            rw [abs_sub_comm]; exact hdrift.1
          have hdv : |((S (K.orderEmbOfFin hKcard j)).2.2.val : ℤ) - ((τ (xOf j)).val : ℤ)| ≤
              (h : ℤ) := by
            rw [abs_sub_comm]; exact hdrift.2
          exact ⟨by omega, by omega⟩
        let δp : Fin ℓ → Fin (6 * t + 1) := fun j ↦
          ⟨((S (K.orderEmbOfFin hKcard j)).2.1.val + 3 * t) - (aVec j).val, by
            have hb := abs_le.mp (hbounds j).1; omega⟩
        let δq : Fin ℓ → Fin (6 * t + 1) := fun j ↦
          ⟨((S (K.orderEmbOfFin hKcard j)).2.2.val + 3 * t) - (π (aVec j)).val, by
            have hb := abs_le.mp (hbounds j).2; omega⟩
        have hKccard : Kᶜ.card = h - ℓ := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
        let pqFree : Fin (h - ℓ) → Fin m × Fin m := fun j ↦ (S (Kᶜ.orderEmbOfFin hKccard j)).2
        refine ⟨(fun i ↦ (origDeleted S).orderEmbOfFin hcardR i,
            fun k ↦ match hdl : delLabel S k with
              | Sum.inl a =>
                Sum.inl (((origDeleted S).orderIsoOfFin hcardR).symm
                  ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨k, hdl⟩⟩⟩)
              | Sum.inr j => Sum.inr j,
            ⟨K, hKcard⟩, aVec, δp, δq, pqFree), ?_, ?_⟩
        · exact hmk_del S hcardR
        · intro k
          split_ifs with hk
          · dsimp only [δp, δq]
            have hkj : K.orderEmbOfFin hKcard ((K.orderIsoOfFin hKcard).symm ⟨k, hk⟩) = k :=
              congrArg Subtype.val ((K.orderIsoOfFin hKcard).apply_symm_apply ⟨k, hk⟩)
            have hp_b := abs_le.mp (hbounds ((K.orderIsoOfFin hKcard).symm ⟨k, hk⟩)).1
            have hq_b := abs_le.mp (hbounds ((K.orderIsoOfFin hKcard).symm ⟨k, hk⟩)).2
            rw [hkj] at hp_b hq_b ⊢
            exact ⟨by omega, by omega⟩
          · dsimp only [pqFree]
            have hkj : Kᶜ.orderEmbOfFin hKccard
                ((Kᶜ.orderIsoOfFin hKccard).symm ⟨k, Finset.mem_compl.mpr hk⟩) = k :=
              congrArg Subtype.val ((Kᶜ.orderIsoOfFin hKccard).apply_symm_apply _)
            rw [hkj]
      choose enc henc_del henc_pq using hex_code
      have hinj : Function.Injective (fun S : E s ↦ enc S.1 S.2) := by
        intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
        dsimp only at hEq
        apply Subtype.ext; dsimp only
        have hdel : ∀ k : Fin h, delLabel S₁ k = delLabel S₂ k := fun k ↦ by
          rw [← henc_del S₁ hS₁ k, ← henc_del S₂ hS₂ k, hEq]
        refine repSeq_eq_of_delLabel_eq hdel fun k ↦ ?_
        have hp₁ := henc_pq S₁ hS₁ k
        have hp₂ := henc_pq S₂ hS₂ k
        rw [hEq] at hp₁
        split_ifs at hp₁ hp₂ with hk
        · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · exact hp₁.trans hp₂.symm
      have hcard_E : (E s).card ≤ Fintype.card Code := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective (fun S : E s ↦ enc S.1 S.2) hinj
      have hcard_Code : Fintype.card Code =
          ((s + h) ^ h * h.choose ℓ * (6 * t + 1) ^ (2 * ℓ)) * m ^ (t + 2 * h) := by
        simp only [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
          card_subtype_card_eq]
        have hexp : s + ℓ + (h - ℓ) + (h - ℓ) = t + 2 * h := by omega
        calc m ^ s * ((s + h) ^ h * (h.choose ℓ * (m ^ ℓ *
              ((6 * t + 1) ^ ℓ * ((6 * t + 1) ^ ℓ * (m * m) ^ (h - ℓ))))))
            = ((s + h) ^ h * h.choose ℓ * ((6 * t + 1) ^ ℓ * (6 * t + 1) ^ ℓ)) *
              (m ^ s * m ^ ℓ * m ^ (h - ℓ) * m ^ (h - ℓ)) := by rw [mul_pow]; ring
          _ = ((s + h) ^ h * h.choose ℓ * (6 * t + 1) ^ (2 * ℓ)) *
              m ^ (s + ℓ + (h - ℓ) + (h - ℓ)) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, show ℓ + ℓ = 2 * ℓ by omega]
          _ = ((s + h) ^ h * h.choose ℓ * (6 * t + 1) ^ (2 * ℓ)) * m ^ (t + 2 * h) := by
            rw [hexp]
      have hch_le : h.choose ℓ ≤ 2 ^ (2 * t) :=
        (Nat.choose_le_two_pow h ℓ).trans (Nat.pow_le_pow_right (by norm_num) hh)
      have h6_le : (6 * t + 1) ^ (2 * ℓ) ≤ (6 * t + 1) ^ (4 * t) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc (E s).card ≤ ((s + h) ^ h * h.choose ℓ * (6 * t + 1) ^ (2 * ℓ)) * m ^ (t + 2 * h) :=
            hcard_Code ▸ hcard_E
        _ ≤ B * m ^ (t + 2 * h) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hsh_le hch_le) h6_le)
  calc (closeRepSeqs m t h π).card
      ≤ ((Finset.range (h + 1)).biUnion E).card := Finset.card_le_card hcov
    _ ≤ ∑ s ∈ Finset.range (h + 1), (E s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ Finset.range (h + 1), (B * m ^ (t + 2 * h)) := Finset.sum_le_sum hEach
    _ = (h + 1) * (B * m ^ (t + 2 * h)) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (2 * t + 1) * (B * m ^ (t + 2 * h)) := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * t + 1) * B * m ^ (t + 2 * h) := by ring

/-! ### 4. PID Degree Bound, Triangle Count, and Lower Bound (Appendix A.2) -/

/-- Maximum-degree bound in $G_{m,t}^{\mathrm{PID}}$ (`eq:pid-degree-app`): for $t \le m$,
every vertex has degree at most $\binom{m}{t} \cdot t! \binom{m}{t}^2$. -/
theorem pidConfusabilityGraph_degree_le {m t : ℕ} (ht : t ≤ m) (π : Equiv.Perm (Fin m)) :
    (pidConfusabilityGraph m t).degree π ≤ m.choose t * (t.factorial * (m.choose t) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hnbhd : (pidConfusabilityGraph (k + t) t).neighborFinset π ⊆
      (pidDescendantsExact t π).biUnion fun τ ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦ τ ∈ pidDescendantsExact t σ := by
    intro σ hσ
    rw [SimpleGraph.mem_neighborFinset, pidAdj_iff] at hσ
    obtain ⟨τ, hτπ, hτσ⟩ := Finset.not_disjoint_iff.mp hσ.2
    exact Finset.mem_biUnion.mpr ⟨τ, hτπ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτσ⟩⟩
  have hpar : ∀ τ ∈ pidDescendantsExact t π,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦ τ ∈ pidDescendantsExact t σ).card ≤
        t.factorial * ((k + t).choose t) ^ 2 := by
    intro τ _
    let τ₀ : Equiv.Perm (Fin k) := (finCongr (Nat.add_sub_cancel k t)).permCongr τ
    have hτeq : (finCongr (Nat.add_sub_cancel k t).symm).permCongr τ₀ = τ := by
      ext i; simp [τ₀]
    have hfilt_eq :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (k + t)) ↦ τ ∈ pidDescendantsExact t σ) =
        pidParents k t τ₀ := by
      rw [← hτeq]; rfl
    rw [hfilt_eq]
    exact card_pidParents_le k t τ₀
  calc (pidConfusabilityGraph (k + t) t).degree π
      = ((pidConfusabilityGraph (k + t) t).neighborFinset π).card :=
        ((pidConfusabilityGraph (k + t) t).card_neighborFinset_eq_degree π).symm
    _ ≤ ((pidDescendantsExact t π).biUnion fun τ ↦
          Finset.univ.filter fun σ ↦ τ ∈ pidDescendantsExact t σ).card :=
        Finset.card_le_card hnbhd
    _ ≤ ∑ τ ∈ pidDescendantsExact t π,
          (Finset.univ.filter fun σ ↦ τ ∈ pidDescendantsExact t σ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ pidDescendantsExact t π, (t.factorial * ((k + t).choose t) ^ 2) :=
        Finset.sum_le_sum hpar
    _ = (pidDescendantsExact t π).card * (t.factorial * ((k + t).choose t) ^ 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (k + t).choose t * (t.factorial * ((k + t).choose t) ^ 2) :=
        Nat.mul_le_mul_right _ (card_pidDescendantsExact_le t π)

/-- Triangle count upper bound in $G_{m,t}^{\mathrm{PID}}$ (`eq:pid-triangle-app`):
for every fixed $t \ge 1$, there exists $B_t \ge 1$ such that for all $m > t$,
$T(G_{m,t}^{\mathrm{PID}}) \le B_t m! m^{5t}$. -/
theorem pidConfusabilityGraph_card_triangles_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ m, t < m →
      ((pidConfusabilityGraph m t).cliqueFinset 3).card ≤ B * m.factorial * m ^ (5 * t) := by
  obtain ⟨C, hC, hclose⟩ := card_closeRepSeqs_le t
  refine ⟨(2 * t + 1) ^ 2 * C, Nat.mul_pos (by positivity) hC, fun m hm ↦ ?_⟩
  classical
  have htm : t ≤ m := le_of_lt hm
  have hm1 : 1 ≤ m := by omega
  have hroot : ∀ π : Equiv.Perm (Fin m),
      (Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
        (pidConfusabilityGraph m t).Adj π p.1 ∧
        (pidConfusabilityGraph m t).Adj p.1 p.2 ∧
        (pidConfusabilityGraph m t).Adj π p.2).card ≤
      (2 * t + 1) ^ 2 * C * m ^ (5 * t) := by
    intro π
    let Pairs := Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
      (pidConfusabilityGraph m t).Adj π p.1 ∧
      (pidConfusabilityGraph m t).Adj p.1 p.2 ∧
      (pidConfusabilityGraph m t).Adj π p.2
    let Target := (Finset.univ : Finset (Fin (2 * t + 1))).sigma fun h ↦
      (Finset.univ : Finset (Fin (2 * t + 1))) ×ˢ closeRepSeqs m t h.val π
    let pickSeq : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → List (Fin m × Fin m × Fin m) :=
      fun a b ↦ (isLeast_repSeq_length_eq_permPatternDist a b).1.choose
    have hpick_len : ∀ a b, (pickSeq a b).length = permPatternDist a b :=
      fun a b ↦ ((isLeast_repSeq_length_eq_permPatternDist a b).1.choose_spec).1
    have hpick_eq : ∀ a b, applyRepSeq a (pickSeq a b) = b :=
      fun a b ↦ ((isLeast_repSeq_length_eq_permPatternDist a b).1.choose_spec).2
    have hdist_of_adj : ∀ {a b : Equiv.Perm (Fin m)},
        (pidConfusabilityGraph m t).Adj a b → permPatternDist a b ≤ t := by
      intro a b hab
      exact (exists_common_pidDescendantExact_iff htm a b).mp
        (Finset.not_disjoint_iff.mp ((pidAdj_iff a b).mp hab).2)
    let enc : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) →
        Σ h : Fin (2 * t + 1), Fin (2 * t + 1) × (Fin h.val → Fin m × Fin m × Fin m) := fun p ↦
      if hp : p ∈ Pairs then
        let hp' := (Finset.mem_filter.mp hp).2
        let S₁ := pickSeq π p.1
        let S₂ := pickSeq p.1 p.2
        have hh₁ : S₁.length ≤ t := (hpick_len π p.1).symm ▸ hdist_of_adj hp'.1
        have hh₂ : S₂.length ≤ t := (hpick_len p.1 p.2).symm ▸ hdist_of_adj hp'.2.1
        ⟨⟨S₁.length + S₂.length, by omega⟩, ⟨S₁.length, by omega⟩,
          fun i ↦ (S₁ ++ S₂)[i.val]'(by simp)⟩
      else ⟨⟨0, by omega⟩, ⟨0, by omega⟩, Fin.elim0⟩
    let dec : (Σ h : Fin (2 * t + 1), Fin (2 * t + 1) × (Fin h.val → Fin m × Fin m × Fin m)) →
        Equiv.Perm (Fin m) × Equiv.Perm (Fin m) := fun ⟨_, h₁, f⟩ ↦
      (applyRepSeq π ((List.ofFn f).take h₁.val), applyRepSeq π (List.ofFn f))
    have hofFn_cat : ∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        List.ofFn (fun i : Fin ((pickSeq π p.1).length + (pickSeq p.1 p.2).length) ↦
          (pickSeq π p.1 ++ pickSeq p.1 p.2)[i.val]'(by simp)) =
        pickSeq π p.1 ++ pickSeq p.1 p.2 := fun p ↦
      List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hmem : ∀ p ∈ Pairs, enc p ∈ Target := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [enc, hp, ↓reduceDIte, Target, Finset.mem_sigma, Finset.mem_univ,
        Finset.mem_product, true_and]
      rw [mem_closeRepSeqs_iff, hofFn_cat p, applyRepSeq_append,
        hpick_eq π p.1, hpick_eq p.1 p.2]
      exact hdist_of_adj hp'.2.2
    have hdec_enc : ∀ p ∈ Pairs, dec (enc p) = p := by
      intro p hp
      simp only [enc, hp, ↓reduceDIte, dec]
      rw [hofFn_cat p, List.take_left, applyRepSeq_append, hpick_eq π p.1, hpick_eq p.1 p.2]
    have hinj : Set.InjOn enc (Pairs : Set _) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      rw [← hdec_enc p₁ hp₁, ← hdec_enc p₂ hp₂, hEq]
    calc Pairs.card ≤ Target.card := Finset.card_le_card_of_injOn enc hmem hinj
      _ = ∑ h : Fin (2 * t + 1), (2 * t + 1) * (closeRepSeqs m t h.val π).card := by
          simp [Target]
      _ ≤ ∑ h : Fin (2 * t + 1), (2 * t + 1) * (C * m ^ (5 * t)) := by
          refine Finset.sum_le_sum fun h _ ↦ Nat.mul_le_mul_left _ ?_
          have hh : h.val ≤ 2 * t := Nat.lt_succ_iff.mp h.isLt
          exact (hclose m h.val hm1 π hh).trans
            (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hm1 (by omega)))
      _ = (2 * t + 1) ^ 2 * C * m ^ (5 * t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  calc ((pidConfusabilityGraph m t).cliqueFinset 3).card
      ≤ ∑ π : Equiv.Perm (Fin m),
          (Finset.univ.filter fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
            (pidConfusabilityGraph m t).Adj π p.1 ∧
            (pidConfusabilityGraph m t).Adj p.1 p.2 ∧
            (pidConfusabilityGraph m t).Adj π p.2).card :=
        card_cliqueFinset_three_le_sum_ordered (pidConfusabilityGraph m t)
    _ ≤ ∑ _π : Equiv.Perm (Fin m), ((2 * t + 1) ^ 2 * C * m ^ (5 * t)) :=
        Finset.sum_le_sum fun π _ ↦ hroot π
    _ = (2 * t + 1) ^ 2 * C * m.factorial * m ^ (5 * t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
        ring

/-- **PID Code Size Lower Bound** (`eq:pid-lower-target`): for every fixed $t \ge 1$, there exist
$c > 0$ and $m_0$ such that for all $m \ge m_0$,
$c \cdot \frac{m! \log_2 m}{m^{3t}} \le M_{\mathrm{PID}}(m, t)$. -/
theorem maxPIDCodeSize_lower_asymptotic {t : ℕ} (ht : 1 ≤ t) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ (3 * t)) ≤
        (maxPIDCodeSize m t : ℝ) := by
  obtain ⟨B, hB, htri⟩ := pidConfusabilityGraph_card_triangles_le ht
  have hdeg : ∀ m, t + 1 ≤ m → ∀ v : Equiv.Perm (Fin m),
      (pidConfusabilityGraph m t).degree v ≤ t.factorial * m ^ (3 * t) := by
    intro m hm v
    calc (pidConfusabilityGraph m t).degree v
        ≤ m.choose t * (t.factorial * (m.choose t) ^ 2) :=
          pidConfusabilityGraph_degree_le (by omega) v
      _ = t.factorial * (m.choose t) ^ 3 := by ring
      _ ≤ t.factorial * (m ^ t) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (choose_le_pow m t) 3)
      _ = t.factorial * m ^ (3 * t) := by rw [← pow_mul, mul_comm t 3]
  have htri' : ∀ m, t + 1 ≤ m →
      ((pidConfusabilityGraph m t).cliqueFinset 3).card ≤ B * m.factorial * m ^ (5 * t) :=
    fun m hm ↦ htri m (by omega)
  have hres := indepNum_lower_asymptotic_of_degree_triangle_bounds
    (fun m ↦ pidConfusabilityGraph m t) (a := 3 * t) (b := 5 * t) (A := t.factorial) (B := B)
    (m₁ := t + 1) (by omega) (by omega) (Nat.factorial_pos t) hB hdeg htri'
  simpa only [maxPIDCodeSize_def'] using hres

/-! ### 5. Combined Bounds for SID and PID Codes (`thm:prelim-bounds`) -/

/-- **Bounds for SID and PID Codes** (`thm:prelim-bounds`): for every fixed integer $t \ge 1$ and
all sufficiently large $m$,
$\Omega_t(m! \log_2 m / m^{2t}) \le M_{\mathrm{SID}}(m, t) \le O_t(m! / m^t)$ and
$\Omega_t(m! \log_2 m / m^{3t}) \le M_{\mathrm{PID}}(m, t) \le O_t(m! / m^t)$. -/
theorem prelim_bounds_sid_and_pid {t : ℕ} (ht : 1 ≤ t) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      c₁ * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ (2 * t)) ≤
        (maxSIDCodeSize m t : ℝ) ∧
      (maxSIDCodeSize m t : ℝ) ≤ c₂ * ((m.factorial : ℝ) / (m : ℝ) ^ t) ∧
      c₃ * ((m.factorial : ℝ) * Real.logb 2 (m : ℝ) / (m : ℝ) ^ (3 * t)) ≤
        (maxPIDCodeSize m t : ℝ) ∧
      (maxPIDCodeSize m t : ℝ) ≤ c₄ * ((m.factorial : ℝ) / (m : ℝ) ^ t) := by
  obtain ⟨c₁, hc₁, m₁, h₁⟩ := maxSIDCodeSize_lower_asymptotic ht
  obtain ⟨c₂, hc₂, m₂, h₂⟩ := maxSIDCodeSize_upper_asymptotic ht
  obtain ⟨c₃, hc₃, m₃, h₃⟩ := maxPIDCodeSize_lower_asymptotic ht
  obtain ⟨c₄, hc₄, m₄, h₄⟩ := maxPIDCodeSize_upper_asymptotic ht
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, max m₁ (max m₂ (max m₃ m₄)), fun m hm ↦ ?_⟩
  have hm₁ : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm₂ : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm₃ : m₃ ≤ m :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm₄ : m₄ ≤ m :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  exact ⟨h₁ m hm₁, h₂ m hm₂, h₃ m hm₃, h₄ m hm₄⟩

end Papers.arxiv_2609_37578
