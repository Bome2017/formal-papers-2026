module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence S. Moss, Arthur Paul Pedersen,
   "Measurable Majorities Are Not Finitely Axiomatizable", arXiv:2606.25954 (v1),
   https://arxiv.org/abs/2606.25954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25954.SocialDecisionFrames
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coherence Characterization and Bounded-Coherence Reflection

Formalizes the Moss–Pedersen majority term language and proves unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that:
1. Every finite nonempty coherent social decision frame is measurable
   (`Papers.arxiv_2606_25954.SocialDecisionFrame.isMeasurable_of_isCoherent`), via the
   Fourier–Motzkin feasibility alternative over $\mathbb{Q}$.
2. Every sentence in the Moss–Pedersen strict-majority term language that is valid on all finite
   measurable frames holds on all finite nonempty frames that are coherent up to some uniform
   finite length bound $M$ (`Papers.arxiv_2606_25954.validOnMeasurable_bounded_coherence`),
   via finite Boolean minterm projection and pigeonhole compactness.

## Main declarations

* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsCoherentUpTo`: Coherence up to length $M$.
* `Papers.arxiv_2606_25954.MajorityTerm`: Boolean terms of the Moss–Pedersen majority language.
* `Papers.arxiv_2606_25954.MajoritySentence`: Sentences built from $\mathsf{A} t$ and
  $\mathsf{M} t$.
* `Papers.arxiv_2606_25954.evalTerm`: Term denotation under a predicate valuation.
* `Papers.arxiv_2606_25954.ModelsAt`: Sentence satisfaction in a frame under a valuation.
* `Papers.arxiv_2606_25954.ValidInFrame`: Frame validity.
* `Papers.arxiv_2606_25954.ValidOnMeasurable`: Validity across all finite measurable frames.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.isMeasurable_of_isCoherent`: Every nonempty finite
  coherent frame admits a rational probability measure representing its majority family.
* `Papers.arxiv_2606_25954.validOnMeasurable_bounded_coherence`: Semantic bounded-coherence
  reflection for `MajoritySentence` without external proof-system axioms.
* `Papers.arxiv_2606_25954.nonvacuity_measurable_fin_four`: Positive intended-domain witness
  of a maximal standard measurable and coherent frame on `Fin 4`.

## Source correspondence

* Section 7 (Corollary 7.3): `SocialDecisionFrame.IsCoherentUpTo`,
  `MajorityTerm`, `MajoritySentence`, `evalTerm`, `ModelsAt`, `ValidInFrame`,
  `ValidOnMeasurable`, `SocialDecisionFrame.isMeasurable_of_isCoherent`,
  `validOnMeasurable_bounded_coherence`.
-/

public section

namespace Papers.arxiv_2606_25954

section LanguageDefs

/-- A social decision frame $\mathscr{M} = (W, \mathcal{M})$ satisfies *coherence up to length $M$*
if no non-empty sequence of length $m \le M$ violates coherence. -/
@[expose] def SocialDecisionFrame.IsCoherentUpTo {W : Type*} [Fintype W] [DecidableEq W]
    (F : SocialDecisionFrame W) (M : ℕ) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), m ≤ M → ∀ A : Fin m → Finset W, ¬ F.ViolatesCoherence hm A

/-- Boolean terms built from atomic predicates $p_n$ ($n \in \mathbb{N}$) in the Moss–Pedersen
language for strict majorities. -/
inductive MajorityTerm : Type
  | atom : ℕ → MajorityTerm
  | top : MajorityTerm
  | bot : MajorityTerm
  | neg : MajorityTerm → MajorityTerm
  | conj : MajorityTerm → MajorityTerm → MajorityTerm
  | disj : MajorityTerm → MajorityTerm → MajorityTerm

/-- Sentences built by Boolean connectives from atomic formulas $\mathsf{A} t$ and
$\mathsf{M} t$ in the Moss–Pedersen term language for strict majorities. -/
inductive MajoritySentence : Type
  | allTrue : MajorityTerm → MajoritySentence
  | majTrue : MajorityTerm → MajoritySentence
  | not : MajoritySentence → MajoritySentence
  | and : MajoritySentence → MajoritySentence → MajoritySentence
  | or : MajoritySentence → MajoritySentence → MajoritySentence
  | imp : MajoritySentence → MajoritySentence → MajoritySentence

/-- Denotation $\llbracket t \rrbracket_\sigma \subseteq W$ of a Boolean term under a predicate
assignment $\sigma : \mathbb{N} \to \mathscr{P}(W)$. -/
@[expose] def evalTerm {W : Type*} [Fintype W] [DecidableEq W] (σ : ℕ → Finset W) :
    MajorityTerm → Finset W
  | .atom n => σ n
  | .top => Finset.univ
  | .bot => ∅
  | .neg t => (evalTerm σ t)ᶜ
  | .conj t₁ t₂ => evalTerm σ t₁ ∩ evalTerm σ t₂
  | .disj t₁ t₂ => evalTerm σ t₁ ∪ evalTerm σ t₂

/-- Satisfaction $(F, \sigma) \models \varphi$ of a Moss–Pedersen sentence in a social decision
frame $F = (W, \mathcal{M})$ under valuation $\sigma$. -/
@[expose] def ModelsAt {W : Type*} [Fintype W] [DecidableEq W] (F : SocialDecisionFrame W)
    (σ : ℕ → Finset W) : MajoritySentence → Prop
  | .allTrue t => evalTerm σ t = Finset.univ
  | .majTrue t => evalTerm σ t ∈ F.majority
  | .not φ => ¬ ModelsAt F σ φ
  | .and φ ψ => ModelsAt F σ φ ∧ ModelsAt F σ ψ
  | .or φ ψ => ModelsAt F σ φ ∨ ModelsAt F σ ψ
  | .imp φ ψ => ModelsAt F σ φ → ModelsAt F σ ψ

/-- Frame validity $F \models \varphi$: $\varphi$ holds under every valuation $\sigma$ on $F$. -/
@[expose] def ValidInFrame {W : Type*} [Fintype W] [DecidableEq W] (F : SocialDecisionFrame W)
    (φ : MajoritySentence) : Prop :=
  ∀ σ : ℕ → Finset W, ModelsAt F σ φ

/-- Validity of $\varphi$ across all finite measurable social decision frames. -/
@[expose] def ValidOnMeasurable (φ : MajoritySentence) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SocialDecisionFrame W),
    F.IsMeasurable → ValidInFrame F φ

end LanguageDefs

section CoherenceToMeasurable

open scoped Matrix

private lemma empty_notMem_majority {W : Type*} [Fintype W] [DecidableEq W]
    {F : SocialDecisionFrame W} (hCoh : F.IsCoherent) :
    (∅ : Finset W) ∉ F.majority := by
  intro hEmpty
  let A : Fin 1 → Finset W := fun _ ↦ ∅
  have hViol : F.ViolatesCoherence (by omega : 0 < 1) A := by
    refine ⟨fun _ ↦ Or.inl hEmpty, fun v ↦ ?_, ?_⟩
    · simp [A]
    · rintro ⟨hTies, _⟩
      exact (hTies 0).1 hEmpty
  exact hCoh 1 (by omega) A hViol

private lemma univ_mem_majority {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {F : SocialDecisionFrame W} (hCoh : F.IsCoherent) :
    Finset.univ ∈ F.majority := by
  by_contra hUniv
  have hEmptyTie : (∅ : Finset W) ∈ F.ties :=
    ⟨empty_notMem_majority hCoh, by simpa only [Finset.compl_empty] using hUniv⟩
  let A : Fin 1 → Finset W := fun _ ↦ ∅
  have hViol : F.ViolatesCoherence (by omega : 0 < 1) A := by
    refine ⟨fun _ ↦ Or.inr hEmptyTie, fun v ↦ ?_, ?_⟩
    · simp [A]
    · rintro ⟨_, hBal⟩
      obtain ⟨v₀⟩ := ‹Nonempty W›
      have hv := (isPerfectlyBalanced_iff_apply A).1 hBal v₀
      simp [A] at hv
  exact hCoh 1 (by omega) A hViol

private lemma nat_cast_mul_den_eq {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (hd : q.den ∣ D) :
    (((D / q.den) * q.num.natAbs : ℕ) : ℚ) = (D : ℚ) * q := by
  have hNumNonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hNatAbs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hNumNonneg
  have hNatCast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hNatAbs]
  have hDenNe : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hDivMul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hNumEq : (q.num : ℚ) = (q.den : ℚ) * q := by
    calc (q.num : ℚ)
        = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := (mul_div_cancel₀ _ hDenNe).symm
      _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
  calc (((D / q.den) * q.num.natAbs : ℕ) : ℚ)
      = ((D / q.den : ℕ) : ℚ) * ((q.num.natAbs : ℕ) : ℚ) := by rw [Nat.cast_mul]
    _ = ((D / q.den : ℕ) : ℚ) * (q.num : ℚ) := by rw [hNatCast]
    _ = ((D / q.den : ℕ) : ℚ) * ((q.den : ℚ) * q) := by rw [hNumEq]
    _ = (D : ℚ) * q := by rw [← mul_assoc, hDivMul]

private lemma finset_toList_map_sum {γ : Type*} (s : Finset γ) (f : γ → ℚ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.sum_eq_multiset_sum]

private lemma list_flatMap_replicate_sum {γ α : Type*} (l : List γ) (c : γ → ℕ) (g : γ → α)
    (f : α → ℚ) :
    ((l.flatMap fun x ↦ List.replicate (c x) (g x)).map f).sum =
      (l.map fun x ↦ (c x : ℚ) * f (g x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, ih]

private lemma fin_sum_getElem_eq_list_map_sum {α : Type*} (L : List α) (f : α → ℚ) :
    ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ _ => simp [Fin.sum_univ_succ]

private lemma exists_rat_weights_of_isCoherent {W : Type*} [Fintype W] [DecidableEq W]
    {F : SocialDecisionFrame W} (hCoh : F.IsCoherent) :
    ∃ x : W → ℚ, (∀ v : W, 0 ≤ x v) ∧
      (∀ A : Finset W, A ∈ F.majority → 1 ≤ ∑ v : W, bipolarVec A v * x v) ∧
      (∀ B : Finset W, B ∈ F.ties → 0 ≤ ∑ v : W, bipolarVec B v * x v) := by
  classical
  let Mset : Finset (Finset W) := Finset.univ.filter (· ∈ F.majority)
  let Hset : Finset (Finset W) := Finset.univ.filter (· ∈ F.ties)
  let ιM := {A : Finset W // A ∈ Mset}
  let ιH := {B : Finset W // B ∈ Hset}
  let D : Matrix ((ιM ⊕ ιH) ⊕ W) W ℚ := Matrix.of fun r v ↦ match r with
    | .inl (.inl a) => -bipolarVec a.1 v
    | .inl (.inr b) => -bipolarVec b.1 v
    | .inr w => if w = v then -1 else 0
  let d : (ιM ⊕ ιH) ⊕ W → ℚ :=
    Sum.elim (Sum.elim (fun _ ↦ (-1 : ℚ)) (fun _ ↦ 0)) (fun _ ↦ 0)
  have hFeas : ∃ x : W → ℚ, D *ᵥ x ≤ d := by
    rw [D.exists_mulVec_le_iff_not_exists_dual d]
    rintro ⟨w, hw, hDw, hwd⟩
    let α : ιM → ℚ := fun a ↦ w (.inl (.inl a))
    let β : ιH → ℚ := fun b ↦ w (.inl (.inr b))
    have hwd_eq : w ⬝ᵥ d = - ∑ a : ιM, α a := by
      simp only [dotProduct, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg,
        mul_one, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, α]
    have hSumPos : 0 < ∑ a : ιM, α a := by linarith
    have hExistsPos : ∃ a₀ : ιM, 0 < α a₀ := by
      by_contra hNo
      push Not at hNo
      have hLe : ∑ a : ιM, α a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hNo a
      linarith
    obtain ⟨a₀, ha₀⟩ := hExistsPos
    let denProd : ℕ := (∏ a : ιM, (α a).den) * (∏ b : ιH, (β b).den)
    have hDenPos : 0 < denProd :=
      Nat.mul_pos (Finset.prod_pos fun a _ ↦ (α a).pos) (Finset.prod_pos fun b _ ↦ (β b).pos)
    let cM : ιM → ℕ := fun a ↦ (denProd / (α a).den) * (α a).num.natAbs
    let cH : ιH → ℕ := fun b ↦ (denProd / (β b).den) * (β b).num.natAbs
    have hcM : ∀ a : ιM, (cM a : ℚ) = (denProd : ℚ) * α a := fun a ↦
      nat_cast_mul_den_eq (hw (.inl (.inl a)))
        (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) _)
    have hcH : ∀ b : ιH, (cH b : ℚ) = (denProd : ℚ) * β b := fun b ↦
      nat_cast_mul_den_eq (hw (.inl (.inr b)))
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)) _)
    have hca₀Pos : 0 < cM a₀ := by
      have hQ : (0 : ℚ) < (cM a₀ : ℚ) := by
        rw [hcM a₀]
        exact mul_pos (Nat.cast_pos.mpr hDenPos) ha₀
      exact Nat.cast_pos.mp hQ
    let lM : List (Finset W) :=
      (Finset.univ : Finset ιM).toList.flatMap fun a ↦ List.replicate (cM a) a.1
    let lH : List (Finset W) :=
      (Finset.univ : Finset ιH).toList.flatMap fun b ↦ List.replicate (cH b) b.1
    let L : List (Finset W) := lM ++ lH
    have ha₀Mem : a₀.1 ∈ L := by
      refine List.mem_append.mpr (Or.inl ?_)
      refine List.mem_flatMap.mpr ⟨a₀, Finset.mem_toList.mpr (Finset.mem_univ a₀), ?_⟩
      exact List.mem_replicate.mpr ⟨hca₀Pos.ne', rfl⟩
    have hLPos : 0 < L.length := List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem ha₀Mem)
    let S : Fin L.length → Finset W := fun i ↦ L[i]
    have hMemS : ∀ i : Fin L.length, S i ∈ F.majority ∪ F.ties := by
      intro i
      have hi : L[i] ∈ L := List.getElem_mem _
      rcases List.mem_append.mp hi with h1 | h2
      · obtain ⟨a, _, haRep⟩ := List.mem_flatMap.mp h1
        dsimp only [S]
        rw [(List.mem_replicate.mp haRep).2]
        exact Or.inl (Finset.mem_filter.mp a.2).2
      · obtain ⟨b, _, hbRep⟩ := List.mem_flatMap.mp h2
        dsimp only [S]
        rw [(List.mem_replicate.mp hbRep).2]
        exact Or.inr (Finset.mem_filter.mp b.2).2
    have hNotAllTies : ¬ (∀ i : Fin L.length, S i ∈ F.ties) := by
      intro hTies
      obtain ⟨i₀, _, hi₀⟩ := List.mem_iff_getElem.mp ha₀Mem
      have hMaj : a₀.1 ∈ F.majority := (Finset.mem_filter.mp a₀.2).2
      have hTie : S ⟨i₀, by omega⟩ ∈ F.ties := hTies ⟨i₀, by omega⟩
      change L[i₀] ∈ F.ties at hTie
      rw [hi₀] at hTie
      exact hTie.1 hMaj
    have hSumBipLe : ∀ v : W, ∑ i : Fin L.length, bipolarVec (S i) v ≤ 0 := by
      intro v
      have hListEq : ∑ i : Fin L.length, bipolarVec (S i) v =
          (L.map fun A ↦ bipolarVec A v).sum :=
        fin_sum_getElem_eq_list_map_sum L fun A ↦ bipolarVec A v
      have hMapSum : (L.map fun A ↦ bipolarVec A v).sum =
          (denProd : ℚ) * (∑ a : ιM, α a * bipolarVec a.1 v +
            ∑ b : ιH, β b * bipolarVec b.1 v) := by
        simp only [L, List.map_append, List.sum_append, lM, lH, list_flatMap_replicate_sum]
        rw [finset_toList_map_sum, finset_toList_map_sum]
        simp_rw [hcM, hcH, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      have hDualV : ∑ a : ιM, α a * bipolarVec a.1 v +
          ∑ b : ιH, β b * bipolarVec b.1 v = - w (.inr v) := by
        have hv := congrFun hDw v
        simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_sum_type, Pi.zero_apply] at hv
        have hDiag : ∑ x : W, (if x = v then (-1 : ℚ) else 0) * w (.inr x) = - w (.inr v) := by
          simp
        rw [hDiag] at hv
        have hM : ∑ a : ιM, (-bipolarVec a.1 v) * α a = - ∑ a : ιM, α a * bipolarVec a.1 v := by
          simp only [neg_mul, Finset.sum_neg_distrib, mul_comm]
        have hH : ∑ b : ιH, (-bipolarVec b.1 v) * β b = - ∑ b : ιH, β b * bipolarVec b.1 v := by
          simp only [neg_mul, Finset.sum_neg_distrib, mul_comm]
        change (∑ a : ιM, -bipolarVec a.1 v * α a) + (∑ b : ιH, -bipolarVec b.1 v * β b) +
            (- w (.inr v)) = 0 at hv
        linarith
      rw [hListEq, hMapSum, hDualV]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr (hw (.inr v)))
    have hBound : ∀ v : W, ∑ i : Fin L.length, binaryIndicator (S i) v ≤ (L.length : ℚ) / 2 := by
      intro v
      have hBip := hSumBipLe v
      have hId : ∑ i : Fin L.length, bipolarVec (S i) v =
          2 * (∑ i : Fin L.length, binaryIndicator (S i) v) - (L.length : ℚ) := by
        simp only [bipolarVec_eq_two_mul_sub_one, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    exact hCoh L.length hLPos S ⟨hMemS, hBound, fun h ↦ hNotAllTies h.1⟩
  obtain ⟨x, hx⟩ := hFeas
  refine ⟨x, fun v ↦ ?_, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
  · have hv := hx (.inr v)
    simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] at hv
    have hEq : ∑ w : W, (if v = w then (-1 : ℚ) else 0) * x w = - x v := by simp
    linarith
  · have ha := hx (.inl (.inl ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩⟩))
    simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, neg_mul,
      Finset.sum_neg_distrib] at ha
    linarith
  · have hb := hx (.inl (.inr ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩⟩))
    simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      neg_mul, Finset.sum_neg_distrib] at hb
    linarith

/-- Every finite nonempty coherent social decision frame is measurable, i.e., its majority family
is represented by a finitely additive rational probability measure $\mu$ on $W$ with threshold
$1/2$. -/
theorem SocialDecisionFrame.isMeasurable_of_isCoherent {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {F : SocialDecisionFrame W} (hCoh : F.IsCoherent) :
    F.IsMeasurable := by
  obtain ⟨x, hxNonneg, hxMaj, hxTies⟩ := exists_rat_weights_of_isCoherent hCoh
  have hUnivSum : 1 ≤ ∑ v : W, x v := by
    have h := hxMaj Finset.univ (univ_mem_majority hCoh)
    simpa using h
  let S : ℚ := ∑ v : W, x v
  have hSPos : 0 < S := lt_of_lt_of_le zero_lt_one hUnivSum
  let μ : W → ℚ := fun v ↦ x v / S
  have hProb : ∑ v : W, μ v = 1 := by
    simp only [μ, ← Finset.sum_div]
    exact div_self hSPos.ne'
  have hBipEq : ∀ A : Finset W,
      ∑ v : W, bipolarVec A v * μ v = 2 * (∑ v ∈ A, μ v) - 1 := by
    intro A
    have hSplit : ∀ v : W, bipolarVec A v * μ v = 2 * (binaryIndicator A v * μ v) - μ v := by
      intro v
      by_cases hv : v ∈ A <;> simp [hv]; ring
    simp_rw [hSplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hProb]
    congr 2
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun v hv ↦ by simp [hv]
    · intro v _ hv
      simp [hv]
  refine ⟨μ, fun v ↦ div_nonneg (hxNonneg v) hSPos.le, hProb, fun A ↦ ?_⟩
  constructor
  · intro hA
    have hPos : 0 < ∑ v : W, bipolarVec A v * μ v := by
      have h1 : (∑ v : W, bipolarVec A v * x v) / S = ∑ v : W, bipolarVec A v * μ v := by
        simp only [μ, mul_div_assoc', Finset.sum_div]
      rw [← h1]
      exact div_pos (lt_of_lt_of_le zero_lt_one (hxMaj A hA)) hSPos
    rw [hBipEq A] at hPos
    linarith
  · intro hGt
    by_contra hNotMaj
    by_cases hComplMaj : Aᶜ ∈ F.majority
    · have hPosC : 0 < ∑ v : W, bipolarVec Aᶜ v * μ v := by
        have h1 : (∑ v : W, bipolarVec Aᶜ v * x v) / S = ∑ v : W, bipolarVec Aᶜ v * μ v := by
          simp only [μ, mul_div_assoc', Finset.sum_div]
        rw [← h1]
        exact div_pos (lt_of_lt_of_le zero_lt_one (hxMaj Aᶜ hComplMaj)) hSPos
      rw [hBipEq Aᶜ] at hPosC
      have hComplSum : ∑ v ∈ A, μ v + ∑ v ∈ Aᶜ, μ v = 1 := by
        rw [Finset.sum_add_sum_compl, hProb]
      linarith
    · have hTieA : A ∈ F.ties := ⟨hNotMaj, hComplMaj⟩
      have hTieAc : Aᶜ ∈ F.ties := ⟨hComplMaj, by simpa using hNotMaj⟩
      have hNonnegA : 0 ≤ ∑ v : W, bipolarVec A v * μ v := by
        have h1 : (∑ v : W, bipolarVec A v * x v) / S = ∑ v : W, bipolarVec A v * μ v := by
          simp only [μ, mul_div_assoc', Finset.sum_div]
        rw [← h1]
        exact div_nonneg (hxTies A hTieA) hSPos.le
      have hNonnegAc : 0 ≤ ∑ v : W, bipolarVec Aᶜ v * μ v := by
        have h1 : (∑ v : W, bipolarVec Aᶜ v * x v) / S = ∑ v : W, bipolarVec Aᶜ v * μ v := by
          simp only [μ, mul_div_assoc', Finset.sum_div]
        rw [← h1]
        exact div_nonneg (hxTies Aᶜ hTieAc) hSPos.le
      rw [hBipEq A] at hNonnegA
      rw [hBipEq Aᶜ] at hNonnegAc
      have hComplSum : ∑ v ∈ A, μ v + ∑ v ∈ Aᶜ, μ v = 1 := by
        rw [Finset.sum_add_sum_compl, hProb]
      linarith

end CoherenceToMeasurable

section BoundedCoherenceReflection

private def atomBoundTerm : MajorityTerm → ℕ
  | .atom n => n + 1
  | .top => 0
  | .bot => 0
  | .neg t => atomBoundTerm t
  | .conj t₁ t₂ => max (atomBoundTerm t₁) (atomBoundTerm t₂)
  | .disj t₁ t₂ => max (atomBoundTerm t₁) (atomBoundTerm t₂)

private def atomBoundSentence : MajoritySentence → ℕ
  | .allTrue t => atomBoundTerm t
  | .majTrue t => atomBoundTerm t
  | .not φ => atomBoundSentence φ
  | .and φ ψ => max (atomBoundSentence φ) (atomBoundSentence ψ)
  | .or φ ψ => max (atomBoundSentence φ) (atomBoundSentence ψ)
  | .imp φ ψ => max (atomBoundSentence φ) (atomBoundSentence ψ)

private noncomputable def pattern {W : Type*} (N : ℕ) (σ : ℕ → Finset W) (v : W) :
    Fin N → Bool :=
  fun i ↦ by classical exact decide (v ∈ σ i.1)

private noncomputable def quotProj {W : Type*} [Fintype W] (N : ℕ) (σ : ℕ → Finset W) :
    W → ↥(Finset.univ.image (pattern N σ)) :=
  fun v ↦ ⟨pattern N σ v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩

private lemma quotProj_surjective {W : Type*} [Fintype W] (N : ℕ) (σ : ℕ → Finset W) :
    Function.Surjective (quotProj N σ) := by
  rintro ⟨α, hα⟩
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hα
  exact ⟨v, rfl⟩

private def canonVal (N : ℕ) (S : Finset (Fin N → Bool)) (n : ℕ) : Finset ↥S :=
  if h : n < N then Finset.univ.filter fun α : ↥S ↦ α.1 ⟨n, h⟩ = true else ∅

private def preimageFinset {W : Type*} [Fintype W] {N : ℕ} {S : Finset (Fin N → Bool)}
    (proj : W → ↥S) (E : Finset ↥S) : Finset W :=
  Finset.univ.filter fun v ↦ proj v ∈ E

private lemma preimageFinset_univ {W : Type*} [Fintype W] {N : ℕ} {S : Finset (Fin N → Bool)}
    (proj : W → ↥S) :
    preimageFinset proj Finset.univ = Finset.univ := by
  ext v; simp [preimageFinset]

private lemma preimageFinset_empty {W : Type*} [Fintype W] {N : ℕ} {S : Finset (Fin N → Bool)}
    (proj : W → ↥S) :
    preimageFinset proj ∅ = ∅ := by
  ext v; simp [preimageFinset]

private lemma preimageFinset_compl {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ}
    {S : Finset (Fin N → Bool)} (proj : W → ↥S) (E : Finset ↥S) :
    preimageFinset proj Eᶜ = (preimageFinset proj E)ᶜ := by
  ext v; simp [preimageFinset]

private lemma preimageFinset_inter {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ}
    {S : Finset (Fin N → Bool)} (proj : W → ↥S) (E₁ E₂ : Finset ↥S) :
    preimageFinset proj (E₁ ∩ E₂) = preimageFinset proj E₁ ∩ preimageFinset proj E₂ := by
  ext v; simp [preimageFinset]

private lemma preimageFinset_union {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ}
    {S : Finset (Fin N → Bool)} (proj : W → ↥S) (E₁ E₂ : Finset ↥S) :
    preimageFinset proj (E₁ ∪ E₂) = preimageFinset proj E₁ ∪ preimageFinset proj E₂ := by
  ext v; simp [preimageFinset]

private lemma preimageFinset_eq_univ_iff {W : Type*} [Fintype W] {N : ℕ}
    {S : Finset (Fin N → Bool)} {proj : W → ↥S} (hSurj : Function.Surjective proj)
    (E : Finset ↥S) :
    preimageFinset proj E = Finset.univ ↔ E = Finset.univ := by
  constructor
  · intro h
    ext α
    obtain ⟨v, rfl⟩ := hSurj α
    have hv : v ∈ preimageFinset proj E := h ▸ Finset.mem_univ v
    simpa [preimageFinset] using hv
  · rintro rfl
    exact preimageFinset_univ proj

private lemma evalTerm_eq_preimageFinset {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (σ : ℕ → Finset W) (t : MajorityTerm) (ht : atomBoundTerm t ≤ N) :
    evalTerm σ t =
      preimageFinset (quotProj N σ)
        (evalTerm (canonVal N (Finset.univ.image (pattern N σ))) t) := by
  induction t with
  | atom n =>
      have hn : n < N := ht
      ext v
      simp only [evalTerm, preimageFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        canonVal, hn, dite_true, pattern, quotProj]
      classical
      simp
  | top =>
      change Finset.univ = preimageFinset (quotProj N σ) Finset.univ
      exact (preimageFinset_univ (quotProj N σ)).symm
  | bot =>
      simp [evalTerm, preimageFinset_empty]
  | neg t ih =>
      simp only [evalTerm, preimageFinset_compl]
      rw [ih ht]
  | conj t₁ t₂ ih₁ ih₂ =>
      have h1 : atomBoundTerm t₁ ≤ N := le_trans (le_max_left _ _) ht
      have h2 : atomBoundTerm t₂ ≤ N := le_trans (le_max_right _ _) ht
      simp only [evalTerm, preimageFinset_inter]
      rw [ih₁ h1, ih₂ h2]
  | disj t₁ t₂ ih₁ ih₂ =>
      have h1 : atomBoundTerm t₁ ≤ N := le_trans (le_max_left _ _) ht
      have h2 : atomBoundTerm t₂ ≤ N := le_trans (le_max_right _ _) ht
      simp only [evalTerm, preimageFinset_union]
      rw [ih₁ h1, ih₂ h2]

private noncomputable def quotFrame {W : Type*} [Fintype W]
    (F : SocialDecisionFrame W) (N : ℕ) (σ : ℕ → Finset W) :
    SocialDecisionFrame ↥(Finset.univ.image (pattern N σ)) where
  majority := {E | preimageFinset (quotProj N σ) E ∈ F.majority}

private lemma modelsAt_iff_quotFrame {W : Type*} [Fintype W] [DecidableEq W]
    (F : SocialDecisionFrame W) (N : ℕ) (σ : ℕ → Finset W) (ψ : MajoritySentence)
    (hψ : atomBoundSentence ψ ≤ N) :
    ModelsAt F σ ψ ↔
      ModelsAt (quotFrame F N σ) (canonVal N (Finset.univ.image (pattern N σ))) ψ := by
  have hSurj := quotProj_surjective N σ
  induction ψ with
  | allTrue t =>
      simp only [ModelsAt]
      rw [evalTerm_eq_preimageFinset N σ t hψ]
      exact preimageFinset_eq_univ_iff hSurj _
  | majTrue t =>
      simp only [ModelsAt, quotFrame, Set.mem_ofPred_eq]
      rw [evalTerm_eq_preimageFinset N σ t hψ]
  | not φ ih =>
      simp only [ModelsAt]
      exact not_congr (ih hψ)
  | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [ModelsAt]
      exact and_congr (ih₁ (le_trans (le_max_left _ _) hψ))
        (ih₂ (le_trans (le_max_right _ _) hψ))
  | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [ModelsAt]
      exact or_congr (ih₁ (le_trans (le_max_left _ _) hψ))
        (ih₂ (le_trans (le_max_right _ _) hψ))
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [ModelsAt]
      exact imp_congr (ih₁ (le_trans (le_max_left _ _) hψ))
        (ih₂ (le_trans (le_max_right _ _) hψ))

private lemma isCoherentUpTo_quotFrame {W : Type*} [Fintype W] [DecidableEq W]
    {F : SocialDecisionFrame W} {M : ℕ} (hCoh : F.IsCoherentUpTo M) (N : ℕ)
    (σ : ℕ → Finset W) :
    (quotFrame F N σ).IsCoherentUpTo M := by
  have hSurj := quotProj_surjective N σ
  have hTies : ∀ E : Finset ↥(Finset.univ.image (pattern N σ)),
      E ∈ (quotFrame F N σ).ties ↔ preimageFinset (quotProj N σ) E ∈ F.ties := by
    intro E
    simp only [SocialDecisionFrame.mem_ties_iff, quotFrame, Set.mem_ofPred_eq,
      preimageFinset_compl]
  intro m hm hLe A hViol
  let B : Fin m → Finset W := fun i ↦ preimageFinset (quotProj N σ) (A i)
  have hInd : ∀ (E : Finset ↥(Finset.univ.image (pattern N σ))) (v : W),
      binaryIndicator (preimageFinset (quotProj N σ) E) v = binaryIndicator E (quotProj N σ v) := by
    intro E v
    by_cases hv : quotProj N σ v ∈ E
    · have hv' : v ∈ preimageFinset (quotProj N σ) E :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      rw [binaryIndicator_apply_of_mem hv', binaryIndicator_apply_of_mem hv]
    · have hv' : v ∉ preimageFinset (quotProj N σ) E :=
        fun h ↦ hv (Finset.mem_filter.mp h).2
      rw [binaryIndicator_apply_of_notMem hv', binaryIndicator_apply_of_notMem hv]
  have hBalEq : IsPerfectlyBalanced B ↔ IsPerfectlyBalanced A := by
    rw [isPerfectlyBalanced_iff_apply, isPerfectlyBalanced_iff_apply]
    simp_rw [B, hInd]
    exact (hSurj.forall (p := fun α ↦ ∑ i : Fin m, binaryIndicator (A i) α = (m : ℚ) / 2)).symm
  refine hCoh m hm hLe B ⟨fun i ↦ ?_, fun v ↦ ?_, fun hBad ↦ ?_⟩
  · rcases hViol.1 i with hM | hT
    · exact Or.inl hM
    · exact Or.inr ((hTies (A i)).1 hT)
  · simp_rw [B, hInd]
    exact hViol.2.1 (quotProj N σ v)
  · exact hViol.2.2 ⟨fun i ↦ (hTies (A i)).2 (hBad.1 i), hBalEq.1 hBad.2⟩

private abbrev FiniteModel (N : ℕ) : Type :=
  Σ S : Finset (Fin N → Bool), Finset (Finset ↥S)

private noncomputable def frameOfFiniteModel {N : ℕ} (c : FiniteModel N) :
    SocialDecisionFrame ↥c.1 :=
  ⟨(c.2 : Set (Finset ↥c.1))⟩

private lemma exists_infinite_unbounded_fiber {C : Type*} [Finite C] (f : ℕ → C) :
    ∃ c : C, ∀ m : ℕ, ∃ M : ℕ, m ≤ M ∧ f M = c := by
  let _ : Fintype C := Fintype.ofFinite C
  by_contra hNo
  push Not at hNo
  choose bound hBound using hNo
  let M : ℕ := (Finset.univ : Finset C).sup bound
  exact hBound (f M) M (Finset.le_sup (Finset.mem_univ (f M))) rfl

/-- **Semantic Bounded-Coherence Reflection**: Every sentence $\varphi$ in the Moss–Pedersen
strict-majority term language that is valid across all finite measurable social decision frames
is already valid in every finite nonempty frame coherent up to some uniform length bound $M$. -/
theorem validOnMeasurable_bounded_coherence (φ : MajoritySentence)
    (hValid : ValidOnMeasurable φ) :
    ∃ M : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SocialDecisionFrame W), F.IsCoherentUpTo M → ValidInFrame F φ := by
  classical
  by_contra hNo
  push Not at hNo
  let N : ℕ := atomBoundSentence φ
  have hBad : ∀ M : ℕ, ∃ (c : FiniteModel N),
      Nonempty ↥c.1 ∧ (frameOfFiniteModel c).IsCoherentUpTo M ∧
        ¬ ModelsAt (frameOfFiniteModel c) (canonVal N c.1) φ := by
    intro M
    obtain ⟨W, instF, instD, instNE, F, hCohM, hNotValid⟩ := hNo M
    have hExistsSigma : ∃ σ : ℕ → Finset W, ¬ ModelsAt F σ φ := by
      simpa [ValidInFrame] using hNotValid
    obtain ⟨σ, hNotAt⟩ := hExistsSigma
    let S : Finset (Fin N → Bool) := Finset.univ.image (pattern N σ)
    let G : SocialDecisionFrame ↥S := quotFrame F N σ
    let maj : Finset (Finset ↥S) := Finset.univ.filter (· ∈ G.majority)
    let c : FiniteModel N := ⟨S, maj⟩
    have hFrameEq : frameOfFiniteModel c = G := by
      ext E
      simp [frameOfFiniteModel, c, maj]
    obtain ⟨v₀⟩ := instNE
    have hNE : Nonempty ↥c.1 :=
      ⟨⟨pattern N σ v₀, Finset.mem_image_of_mem _ (Finset.mem_univ v₀)⟩⟩
    have hCohC : (frameOfFiniteModel c).IsCoherentUpTo M := by
      rw [hFrameEq]
      exact isCoherentUpTo_quotFrame hCohM N σ
    have hNotAtC : ¬ ModelsAt (frameOfFiniteModel c) (canonVal N c.1) φ := by
      rw [hFrameEq]
      exact (modelsAt_iff_quotFrame F N σ φ le_rfl).not.mp hNotAt
    exact ⟨c, hNE, hCohC, hNotAtC⟩
  choose cfg hCfgNE hCfgCoh hCfgNotAt using hBad
  obtain ⟨c₀, hc₀Unbounded⟩ := exists_infinite_unbounded_fiber cfg
  obtain ⟨M₀, _, hM₀⟩ := hc₀Unbounded 0
  have hNE₀ : Nonempty ↥c₀.1 := hM₀ ▸ hCfgNE M₀
  have hNotAt₀ : ¬ ModelsAt (frameOfFiniteModel c₀) (canonVal N c₀.1) φ := by
    subst hM₀
    exact hCfgNotAt M₀
  have hCoh₀ : (frameOfFiniteModel c₀).IsCoherent := by
    intro m hm A
    obtain ⟨M, hmLe, hMEq⟩ := hc₀Unbounded m
    have hCohM : (frameOfFiniteModel c₀).IsCoherentUpTo M := by
      subst hMEq
      exact hCfgCoh M
    exact hCohM m hm hmLe A
  have hMeas₀ : (frameOfFiniteModel c₀).IsMeasurable :=
    @SocialDecisionFrame.isMeasurable_of_isCoherent ↥c₀.1 inferInstance inferInstance hNE₀
      (frameOfFiniteModel c₀) hCoh₀
  have hValid₀ : ValidInFrame (frameOfFiniteModel c₀) φ :=
    hValid ↥c₀.1 (frameOfFiniteModel c₀) hMeas₀
  exact hNotAt₀ (hValid₀ (canonVal N c₀.1))

end BoundedCoherenceReflection

section PositiveWitness

/-- Intended-domain positive non-vacuity check: on the $4$-voter electorate `Fin 4`, the
probability weights $(2/5, 1/5, 1/5, 1/5)$ define a maximal standard social decision frame that is
both measurable and coherent. -/
theorem nonvacuity_measurable_fin_four :
    ∃ F : SocialDecisionFrame (Fin 4),
      F.IsMaximal ∧ F.IsMeasurable ∧ F.IsCoherent := by
  let μ : Fin 4 → ℚ := fun i ↦ if i = 0 then 2 / 5 else 1 / 5
  let F : SocialDecisionFrame (Fin 4) :=
    ⟨{A : Finset (Fin 4) | (1 : ℚ) / 2 < ∑ v ∈ A, μ v}⟩
  have hProb : ∑ v : Fin 4, μ v = 1 := by
    simp only [Fin.sum_univ_four, μ]
    norm_num
  have hPos : ∀ v : Fin 4, 0 < μ v := by
    intro v
    fin_cases v <;> simp [μ]
  have hNoHalf : ∀ A : Finset (Fin 4), ∑ v ∈ A, μ v ≠ 1 / 2 := by
    intro A hEq
    have hMul : 5 * ∑ v ∈ A, μ v = ∑ v ∈ A, (if v = (0 : Fin 4) then (2 : ℚ) else 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      fin_cases v <;> simp [μ]; norm_num
    rw [hEq] at hMul
    have hNat : ∃ n : ℕ, (n : ℚ) = ∑ v ∈ A, (if v = (0 : Fin 4) then (2 : ℚ) else 1) :=
      ⟨∑ v ∈ A, (if v = (0 : Fin 4) then (2 : ℕ) else 1), by
        push_cast
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> norm_num⟩
    obtain ⟨n, hn⟩ := hNat
    rw [← hn] at hMul
    have h5Eq : 2 * n = 5 := by
      have hQ : (2 * n : ℚ) = 5 := by linarith
      exact_mod_cast hQ
    omega
  have hMeas : F.IsMeasurable :=
    ⟨μ, fun v ↦ (hPos v).le, hProb, fun _ ↦ Iff.rfl⟩
  have hStd : F.IsStandard := by
    refine ⟨⟨2, by decide⟩, fun A hGt ↦ ?_, fun A hMem ↦ ?_⟩
    · simp only [Fintype.card_fin] at hGt
      have hLe : (3 : ℚ) * (1 / 5) ≤ ∑ v ∈ A, μ v := by
        calc (3 : ℚ) * (1 / 5) ≤ (A.card : ℚ) * (1 / 5) := by
              have hC : (3 : ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hGt
              linarith
          _ = ∑ _v ∈ A, (1 / 5 : ℚ) := by simp
          _ ≤ ∑ v ∈ A, μ v := Finset.sum_le_sum fun v _ ↦ by
              fin_cases v <;> simp [μ]; norm_num
      change (1 : ℚ) / 2 < ∑ v ∈ A, μ v
      linarith
    · by_contra hLt
      simp only [Fintype.card_fin] at hLt
      have hLe1 : A.card ≤ 1 := by omega
      have hSumLe : ∑ v ∈ A, μ v ≤ 2 / 5 := by
        rcases Finset.card_le_one_iff_subset_singleton.mp hLe1 with ⟨x, hx⟩
        calc ∑ v ∈ A, μ v ≤ ∑ v ∈ ({x} : Finset (Fin 4)), μ v :=
              Finset.sum_le_sum_of_subset_of_nonneg hx fun v _ _ ↦ (hPos v).le
          _ = μ x := Finset.sum_singleton _ _
          _ ≤ 2 / 5 := by fin_cases x <;> simp [μ] <;> norm_num
      change (1 : ℚ) / 2 < ∑ v ∈ A, μ v at hMem
      linarith
  have hMax : F.IsMaximal := by
    refine ⟨hStd, fun A _ ↦ ?_⟩
    have hSumC : ∑ v ∈ A, μ v + ∑ v ∈ Aᶜ, μ v = 1 := by
      rw [Finset.sum_add_sum_compl, hProb]
    have hNe := hNoHalf A
    change Xor ((1 : ℚ) / 2 < ∑ v ∈ A, μ v) ((1 : ℚ) / 2 < ∑ v ∈ Aᶜ, μ v)
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · right
      exact ⟨by linarith, not_lt.mpr hLt.le⟩
    · left
      exact ⟨hGt, by linarith⟩
  have hCoh : F.IsCoherent := by
    intro m hm A hViol
    have hTies : F.ties = ∅ := hMax.ties_eq_empty
    have hMaj : ∀ i : Fin m, A i ∈ F.majority := by
      intro i
      have hi := hViol.1 i
      rw [hTies, Set.union_empty] at hi
      exact hi
    have hSumGt : (m : ℚ) / 2 < ∑ i : Fin m, ∑ v ∈ A i, μ v := by
      calc (m : ℚ) / 2
          = ∑ _i : Fin m, ((1 : ℚ) / 2) := by simp; ring
        _ < ∑ i : Fin m, ∑ v ∈ A i, μ v :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ hMaj i
    have hSwap : ∑ i : Fin m, ∑ v ∈ A i, μ v =
        ∑ v : Fin 4, μ v * ∑ i : Fin m, binaryIndicator (A i) v := by
      have hInner : ∀ i : Fin m,
          ∑ v ∈ A i, μ v = ∑ v : Fin 4, μ v * binaryIndicator (A i) v := by
        intro i
        rw [← Finset.sum_subset (Finset.subset_univ (A i))]
        · refine Finset.sum_congr rfl fun v hv ↦ by simp [hv]
        · intro v _ hv
          simp [hv]
      simp_rw [hInner, Finset.mul_sum]
      exact Finset.sum_comm
    have hSumLe : ∑ v : Fin 4, μ v * ∑ i : Fin m, binaryIndicator (A i) v ≤ (m : ℚ) / 2 := by
      calc ∑ v : Fin 4, μ v * ∑ i : Fin m, binaryIndicator (A i) v
          ≤ ∑ v : Fin 4, μ v * ((m : ℚ) / 2) :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hViol.2.1 v) (hPos v).le
        _ = (∑ v : Fin 4, μ v) * ((m : ℚ) / 2) := by rw [← Finset.sum_mul]
        _ = (m : ℚ) / 2 := by rw [hProb, one_mul]
    linarith
  exact ⟨F, hMax, hMeas, hCoh⟩

end PositiveWitness

end Papers.arxiv_2606_25954
