module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.DobrushinSokal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Subset Ursell Bounds (Lemma 5.3)

This module formalizes Lemma 5.3 (`\label{lem:dobrushin-sokal-subsets}`) and its strict-superset
variant from `arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».dobrushin_sokal_subsets`: subset Ursell bound
  $\sum_{S \Subset \mathbb X : x \in S} \zeta^S |\varphi(S)| \le \zeta(x) \Gamma_A(x) \le A(x)$.
* `Papers.«arxiv-2606.29404».dobrushin_sokal_subsets_sdiff_singleton`: strict-superset bound
  $\sum_{S \Subset \mathbb X : \{x\} \subsetneq S} \zeta^S |\varphi(S)| \le
  \zeta(x) (\Gamma_A(x) - 1)$.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 5.4 (`\label{lem:dobrushin-sokal-subsets}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

private lemma finsetConfig_injective_su {X : Type*} :
    Function.Injective (finsetConfig : Finset X → X →₀ ℕ) := fun S₁ S₂ h ↦
  Finset.ext fun y ↦ by
    have hy := congrArg (fun f : X →₀ ℕ ↦ f y) h
    rw [finsetConfig_apply, finsetConfig_apply] at hy
    by_cases h1 : y ∈ S₁ <;> by_cases h2 : y ∈ S₂ <;> simp_all

private lemma finsetConfig_union_of_disjoint {X : Type*} [DecidableEq X] {A B : Finset X}
    (h : Disjoint A B) : finsetConfig (A ∪ B) = finsetConfig A + finsetConfig B := by
  rw [finsetConfig_def, finsetConfig_def, finsetConfig_def, Finset.sum_union h]

private lemma finsetConfig_insert_of_notMem {X : Type*} [DecidableEq X] {x : X} {S : Finset X}
    (hx : x ∉ S) : finsetConfig (insert x S) = diracConfig x + finsetConfig S := by
  rw [finsetConfig_def, Finset.sum_insert hx, ← finsetConfig_def]

private lemma finsetPow_union_of_disjoint {X M : Type*} [DecidableEq X] [CommMonoid M]
    (w : X → M) {A B : Finset X} (h : Disjoint A B) :
    finsetPow w (A ∪ B) = finsetPow w A * finsetPow w B := by
  rw [finsetPow_def, finsetPow_def, finsetPow_def, Finset.prod_union h]

private lemma finsetPow_insert_of_notMem {X M : Type*} [DecidableEq X] [CommMonoid M] (w : X → M)
    {x : X} {S : Finset X} (hx : x ∉ S) : finsetPow w (insert x S) = w x * finsetPow w S := by
  rw [finsetPow_def, Finset.prod_insert hx, ← finsetPow_def]

private lemma finsetConfig_eq_zero_iff {X : Type*} (S : Finset X) :
    finsetConfig S = 0 ↔ S = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := congrArg (fun f : X →₀ ℕ ↦ f x) h
  rw [finsetConfig_apply] at h1
  simp [hx] at h1

private lemma multiChoose_finsetConfig_of_subset {X : Type*} {S Y : Finset X} (hYS : Y ⊆ S) :
    multiChoose (finsetConfig S) (finsetConfig Y) = 1 := by
  have hle : finsetConfig Y ≤ finsetConfig S := fun x ↦ by
    rw [finsetConfig_apply, finsetConfig_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hYS h1) h2
    · exact zero_le_one
    · exact le_rfl
  rw [multiChoose_def]; simp only [hle, ↓reduceIte]; unfold Finsupp.prod
  refine Finset.prod_eq_one fun x hx ↦ ?_
  rw [Finsupp.mem_support_iff, finsetConfig_apply] at hx
  dsimp only
  split_ifs at hx with hxS
  · rw [finsetConfig_apply, finsetConfig_apply]; simp only [hxS, ↓reduceIte]
    split_ifs <;> decide
  · exact absurd rfl hx

private lemma sum_poissonAntidiag_finsetConfig {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    (S : Finset X) (g : (X →₀ ℕ) → (X →₀ ℕ) → M) :
    ∑ kk' ∈ poissonAntidiag (finsetConfig S), g kk'.1 kk'.2 =
      ∑ Y ∈ S.powerset, g (finsetConfig Y) (finsetConfig (S \ Y)) := by
  symm
  refine Finset.sum_bij (fun Y _ ↦ (finsetConfig Y, finsetConfig (S \ Y)))
    (fun Y hY ↦ mem_poissonAntidiag.mpr (by
      rw [← finsetConfig_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hY)]))
    (fun Y₁ _ Y₂ _ heq ↦ finsetConfig_injective_su (congrArg Prod.fst heq))
    (fun ⟨k₁, k₂⟩ hkk' ↦ by
      have hadd := mem_poissonAntidiag.mp hkk'
      have hsub : k₁.support ⊆ S := fun y hy ↦ by
        have hk1 : 1 ≤ k₁ y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hy)
        have hsum : k₁ y + k₂ y = finsetConfig S y := by
          simpa [Finsupp.add_apply] using congrArg (fun f : X →₀ ℕ ↦ f y) hadd
        rw [finsetConfig_apply] at hsum; by_contra hyS; simp [hyS] at hsum; lia
      have hk1_eq : finsetConfig k₁.support = k₁ := by
        ext y
        have hsum : k₁ y + k₂ y = finsetConfig S y := by
          simpa [Finsupp.add_apply] using congrArg (fun f : X →₀ ℕ ↦ f y) hadd
        rw [finsetConfig_apply] at hsum ⊢
        by_cases hy : y ∈ k₁.support
        · have hyS : y ∈ S := hsub hy; simp only [hyS, ↓reduceIte] at hsum
          have hk1 : k₁ y ≠ 0 := Finsupp.mem_support_iff.mp hy; simp only [hy, ↓reduceIte]; lia
        · simp [hy, Finsupp.notMem_support_iff.mp hy]
      have hk2_eq : finsetConfig (S \ k₁.support) = k₂ := by
        have h1 : finsetConfig k₁.support + finsetConfig (S \ k₁.support) =
            finsetConfig k₁.support + k₂ := by
          rw [← finsetConfig_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hsub, hk1_eq, hadd]
        exact add_left_cancel h1
      exact ⟨k₁.support, Finset.mem_powerset.mpr hsub, Prod.ext hk1_eq hk2_eq⟩)
    fun _ _ ↦ rfl

private lemma convBoltzmann_insert_finset_sum_le {X : Type*} [DecidableEq X] (V : Potential X)
    (ζe : X → ℝ≥0∞) (x : X) (F R' B : Finset X) (hFR' : Disjoint F R') (hR'B : Disjoint R' B) :
    ∑ S ∈ F.powerset, finsetPow ζe S *
        ‖convBoltzmann V (diracConfig x + finsetConfig R') (finsetConfig S) (finsetConfig B)‖ₑ ≤
      ∑ Y ∈ F.powerset, ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
        (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
          ‖convBoltzmann V (finsetConfig (R' ∪ Y)) (finsetConfig Z) (finsetConfig B)‖ₑ) := by
  have hterm : ∀ S ∈ F.powerset, finsetPow ζe S *
        ‖convBoltzmann V (diracConfig x + finsetConfig R') (finsetConfig S) (finsetConfig B)‖ₑ ≤
      ∑ Y ∈ S.powerset, ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
        (finsetPow ζe Y * (finsetPow ζe (S \ Y) *
          ‖convBoltzmann V (finsetConfig (R' ∪ Y))
            (finsetConfig (S \ Y)) (finsetConfig B)‖ₑ)) := by
    intro S hS
    have hSF : S ⊆ F := Finset.mem_powerset.mp hS
    rw [convBoltzmann_eq_sum_ksKernel,
      sum_poissonAntidiag_finsetConfig S (fun k₁ k₂ ↦
        (multiChoose (finsetConfig S) k₁ : ℂ) *
          ksKernel V (diracConfig x) k₁ (finsetConfig R' + finsetConfig B) *
          convBoltzmann V (finsetConfig R' + k₁) k₂ (finsetConfig B))]
    refine (mul_le_mul_right (eNorm_sum_le _ _) _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Y hY ↦ ?_
    have hYS : Y ⊆ S := Finset.mem_powerset.mp hY
    have hDR'Y : Disjoint R' Y := (hFR'.mono_left (hYS.trans hSF)).symm
    rw [multiChoose_finsetConfig_of_subset hYS, Nat.cast_one, one_mul,
      ← finsetConfig_union_of_disjoint hR'B, ← finsetConfig_union_of_disjoint hDR'Y, eNorm_mul]
    simp only [finsetPow_def]
    rw [← Finset.prod_sdiff hYS]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  simp_rw [Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun ⟨S, Y⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hSF, hYS⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hYS).trans (Finset.mem_powerset.mp hSF)),
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp hSF) Finset.Subset.rfl)⟩)
    (fun ⟨S₁, Y₁⟩ hp₁ ⟨S₂, Y₂⟩ hp₂ heq ↦ by
      have h1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2
      have h2 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2
      rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hrest⟩
      have hs : S₁ \ Y₁ = S₂ \ Y₁ := by simpa using hrest
      have hu := congrArg (Y₁ ∪ ·) hs
      rw [Finset.union_sdiff_of_subset h1, Finset.union_sdiff_of_subset h2] at hu
      exact Sigma.ext hu (by simp))
    (fun ⟨Y, Z⟩ hp ↦ by
      rcases Finset.mem_sigma.mp hp with ⟨hYF, hZFY⟩
      have hDisj : Disjoint Y Z :=
        disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hZFY)
      refine ⟨⟨Y ∪ Z, Y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.mem_powerset.mp hYF) ((Finset.mem_powerset.mp hZFY).trans Finset.sdiff_subset)),
        Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
      exact Sigma.ext rfl (by simp [Finset.union_sdiff_cancel_left hDisj]))
    fun _ _ ↦ rfl

private lemma convBoltzmann_subsets_bound {X : Type*} {V : Potential X}
    (hV0 : ∀ y : X, V (diracConfig y) = 0) {ζ A : X → ℝ}
    (hcond : ∀ y : X, ENNReal.ofReal (ζ y) * gammaProd V A y ≤ ENNReal.ofReal (A y))
    (F R B : Finset X) (hFR : Disjoint F R) (hFB : Disjoint F B) (hRB : Disjoint R B) :
    finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) R * ∑ S ∈ F.powerset,
        finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S *
          ‖convBoltzmann V (finsetConfig R) (finsetConfig S) (finsetConfig B)‖ₑ ≤
      finsetPow (fun y ↦ ENNReal.ofReal (A y)) R := by
  classical
  let ζe : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ζ y)
  let Ae : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (A y)
  suffices hwf : ∀ p : ℕ × ℕ, ∀ F R B : Finset X, F.card = p.1 → R.card = p.2 →
      Disjoint F R → Disjoint F B → Disjoint R B →
      finsetPow ζe R * ∑ S ∈ F.powerset, finsetPow ζe S *
          ‖convBoltzmann V (finsetConfig R) (finsetConfig S) (finsetConfig B)‖ₑ ≤
        finsetPow Ae R from hwf (F.card, R.card) F R B rfl rfl hFR hFB hRB
  intro p
  induction p using WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf with
  | h p ih =>
    rcases p with ⟨p1, p2⟩
    intro F R B hp1 hp2 hFR hFB hRB
    dsimp only at hp1 hp2
    by_cases hR : R = ∅
    · subst hR
      rw [finsetConfig_empty, finsetPow_empty, one_mul, finsetPow_empty, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hSne
        rw [convBoltzmann_zero_left, convOne_of_ne_zero ((finsetConfig_eq_zero_iff S).not.mpr hSne),
          eNorm_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset F)) hnot
    · rcases Finset.nonempty_iff_ne_empty.mpr hR with ⟨x, hxR⟩
      let R' := R.erase x
      have hxR' : x ∉ R' := Finset.notMem_erase x R
      have hRR' : R = insert x R' := (Finset.insert_erase hxR).symm
      have hxF : x ∉ F := Finset.disjoint_right.mp hFR hxR
      have hxB : x ∉ B := Finset.disjoint_left.mp hRB hxR
      have hFR' : Disjoint F R' := hFR.mono_right (Finset.erase_subset x R)
      have hR'B : Disjoint R' B := hRB.mono_left (Finset.erase_subset x R)
      rw [hRR', finsetConfig_insert_of_notMem hxR', finsetPow_insert_of_notMem _ hxR',
        finsetPow_insert_of_notMem _ hxR']
      have hstep := convBoltzmann_insert_finset_sum_le V ζe x F R' B hFR' hR'B
      have hih_term : ∀ Y ∈ F.powerset,
          ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
            (finsetPow ζe R' * (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
              ‖convBoltzmann V (finsetConfig (R' ∪ Y)) (finsetConfig Z) (finsetConfig B)‖ₑ)) ≤
          finsetPow Ae R' *
            (‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
              finsetPow Ae Y) := fun Y hY ↦ by
        have hYF : Y ⊆ F := Finset.mem_powerset.mp hY
        have hR'Y : Disjoint R' Y := (hFR'.mono_left hYF).symm
        have hlex : Prod.Lex (· < ·) (· < ·) ((F \ Y).card, (R' ∪ Y).card) (p1, p2) := by
          rw [← hp1, ← hp2]
          by_cases hYe : Y = ∅
          · subst hYe; rw [Finset.sdiff_empty, Finset.union_empty]
            exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem hxR)
          · exact Prod.Lex.left _ _ (Finset.card_lt_card
              (Finset.sdiff_ssubset hYF (Finset.nonempty_iff_ne_empty.mpr hYe)))
        have hD1 : Disjoint (F \ Y) (R' ∪ Y) := Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_left.mpr fun y hy hyR' ↦
            Finset.disjoint_left.mp hFR' (Finset.sdiff_subset hy) hyR', disjoint_sdiff_self_left⟩
        have hD2 : Disjoint (F \ Y) B := Finset.disjoint_left.mpr fun y hy hyB ↦
          Finset.disjoint_left.mp hFB (Finset.sdiff_subset hy) hyB
        have hD3 : Disjoint (R' ∪ Y) B := Finset.disjoint_union_left.mpr
          ⟨hR'B, Finset.disjoint_left.mpr fun y hy hyB ↦ Finset.disjoint_left.mp hFB (hYF hy) hyB⟩
        have hbd := ih _ hlex (F \ Y) (R' ∪ Y) B rfl rfl hD1 hD2 hD3
        rw [finsetPow_union_of_disjoint ζe hR'Y, finsetPow_union_of_disjoint Ae hR'Y] at hbd
        calc ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
              (finsetPow ζe R' * (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
                ‖convBoltzmann V (finsetConfig (R' ∪ Y)) (finsetConfig Z) (finsetConfig B)‖ₑ))
            = ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                ((finsetPow ζe R' * finsetPow ζe Y) * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
                  ‖convBoltzmann V (finsetConfig (R' ∪ Y))
                    (finsetConfig Z) (finsetConfig B)‖ₑ) := by ring
          _ ≤ ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                (finsetPow Ae R' * finsetPow Ae Y) := mul_le_mul_right hbd _
          _ = finsetPow Ae R' *
                (‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                  finsetPow Ae Y) := by ring
      calc ζe x * finsetPow ζe R' * ∑ S ∈ F.powerset, finsetPow ζe S *
              ‖convBoltzmann V (diracConfig x + finsetConfig R') (finsetConfig S)
                (finsetConfig B)‖ₑ
          ≤ ζe x * finsetPow ζe R' * ∑ Y ∈ F.powerset,
              ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
                  ‖convBoltzmann V (finsetConfig (R' ∪ Y)) (finsetConfig Z)
                    (finsetConfig B)‖ₑ) := mul_le_mul_right hstep _
        _ = ζe x * ∑ Y ∈ F.powerset,
              ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                (finsetPow ζe R' * (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
                  ‖convBoltzmann V (finsetConfig (R' ∪ Y)) (finsetConfig Z)
                    (finsetConfig B)‖ₑ)) := by
              rw [mul_assoc, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ζe x * ∑ Y ∈ F.powerset, finsetPow Ae R' *
              (‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                finsetPow Ae Y) := mul_le_mul_right (Finset.sum_le_sum hih_term) _
        _ = finsetPow Ae R' * (ζe x * ∑ Y ∈ F.powerset,
              ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                finsetPow Ae Y) := by
              rw [← Finset.mul_sum]; ring
        _ ≤ finsetPow Ae R' * (ζe x * gammaProd V A x) := by
              refine mul_le_mul_right (mul_le_mul_right ?_ _) _
              let insRB := @insert X (Finset X) (@Finset.instInsert X (Classical.decEq X))
                x (R' ∪ B)
              have hdisj_emb : ∀ Y : F.powerset, Disjoint Y.1 insRB := fun Y ↦ by
                have hYF := Finset.mem_powerset.mp Y.2
                rw [Finset.disjoint_left]; intro y hy hmem
                have hmem' : y ∈ @insert X (Finset X)
                    (@Finset.instInsert X (Classical.decEq X)) x (R' ∪ B) := hmem
                rw [@Finset.mem_insert X (Classical.decEq X)] at hmem'
                rcases hmem' with rfl | hRB'
                · exact hxF (hYF hy)
                · rcases Finset.mem_union.mp hRB' with hyR' | hyB
                  · exact Finset.disjoint_left.mp hFR' (hYF hy) hyR'
                  · exact Finset.disjoint_left.mp hFB (hYF hy) hyB
              let emb : F.powerset → {Y : Finset X // Disjoint Y insRB} := fun Y ↦
                ⟨Y.1, hdisj_emb Y⟩
              have hinj : Function.Injective emb := fun _ _ h ↦
                Subtype.ext (congrArg (fun Z : {Y : Finset X // Disjoint Y insRB} ↦ Z.1) h)
              have hle_sum : ∑ Y ∈ F.powerset,
                    ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (R' ∪ B))‖ₑ *
                      finsetPow Ae Y ≤
                  ∑' Y : {Y : Finset X // Disjoint Y insRB},
                    ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig (R' ∪ B))‖ₑ *
                      finsetPow Ae Y.1 := by
                rw [← Finset.sum_coe_sort F.powerset]
                refine (sum_le_tsum (Finset.univ : Finset F.powerset)).trans ?_
                exact tsum_comp_le_tsum_of_injective hinj
                  fun Y : {Y : Finset X // Disjoint Y insRB} ↦
                    ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig (R' ∪ B))‖ₑ *
                      finsetPow Ae Y.1
              exact hle_sum.trans ((ksKernel_alpha_tsum_le_dobrushinProd V A
                (by simp [hxR', hxB])).trans_eq
                (dobrushinProd_eq_gammaProd_of_diracConfig_zero V A x (hV0 x)))
        _ ≤ finsetPow Ae R' * Ae x := mul_le_mul_right (hcond x) _
        _ = Ae x * finsetPow Ae R' := mul_comm _ _

private lemma ursell_finset_sum_le_mul_gammaProd {X : Type*} [DecidableEq X] {V : Potential X}
    (hV0 : ∀ y : X, V (diracConfig y) = 0) {ζ A : X → ℝ}
    (hcond : ∀ y : X, ENNReal.ofReal (ζ y) * gammaProd V A y ≤ ENNReal.ofReal (A y))
    {x : X} {F : Finset X} (hxF : x ∉ F) :
    ∑ S ∈ F.powerset, finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) (insert x S) *
        ‖ursellFun V (finsetConfig (insert x S))‖ₑ ≤
      ENNReal.ofReal (ζ x) * gammaProd V A x := by
  let ζe : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ζ y)
  let Ae : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (A y)
  have hlhs_eq : ∑ S ∈ F.powerset, finsetPow ζe (insert x S) *
        ‖ursellFun V (finsetConfig (insert x S))‖ₑ =
      ζe x * ∑ S ∈ F.powerset, finsetPow ζe S *
        ‖convBoltzmann V (diracConfig x + finsetConfig ∅) (finsetConfig S) (finsetConfig ∅)‖ₑ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hxS : x ∉ S := fun hx ↦ hxF (Finset.mem_powerset.mp hS hx)
    rw [finsetPow_insert_of_notMem ζe hxS, finsetConfig_empty, add_zero,
      convBoltzmann_diracConfig_zero, shiftDeriv_apply, finsetConfig_insert_of_notMem hxS,
      mul_assoc]
  have hstep := convBoltzmann_insert_finset_sum_le V ζe x F ∅ ∅
    (Finset.disjoint_empty_right F) (Finset.disjoint_empty_right ∅)
  have hterm : ∀ Y ∈ F.powerset,
      ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig (∅ ∪ ∅))‖ₑ *
        (finsetPow ζe Y * ∑ Z ∈ (F \ Y).powerset, finsetPow ζe Z *
          ‖convBoltzmann V (finsetConfig (∅ ∪ Y)) (finsetConfig Z) (finsetConfig ∅)‖ₑ) ≤
      ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig ∅)‖ₑ * finsetPow Ae Y := by
    intro Y _
    rw [Finset.empty_union, Finset.empty_union]
    exact mul_le_mul_right (convBoltzmann_subsets_bound hV0 hcond (F \ Y) Y ∅
      disjoint_sdiff_self_left (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _)) _
  let ins0 := @insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) x ∅
  have hdisj_emb : ∀ Y : F.powerset, Disjoint Y.1 ins0 := fun Y ↦ by
    have hYF := Finset.mem_powerset.mp Y.2
    rw [Finset.disjoint_left]; intro y hy hmem
    have hmem' : y ∈ @insert X (Finset X)
        (@Finset.instInsert X (Classical.decEq X)) x ∅ := hmem
    rw [@Finset.mem_insert X (Classical.decEq X)] at hmem'
    rcases hmem' with rfl | hemp
    · exact hxF (hYF hy)
    · exact Finset.notMem_empty y hemp
  let emb : F.powerset → {Y : Finset X // Disjoint Y ins0} := fun Y ↦ ⟨Y.1, hdisj_emb Y⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (fun Z : {Y : Finset X // Disjoint Y ins0} ↦ Z.1) h)
  have htsum : ∑ Y ∈ F.powerset,
        ‖ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig ∅)‖ₑ * finsetPow Ae Y ≤
      gammaProd V A x := by
    rw [← Finset.sum_coe_sort F.powerset]
    refine ((sum_le_tsum (Finset.univ : Finset F.powerset)).trans
      (tsum_comp_le_tsum_of_injective hinj fun Y : {Y : Finset X // Disjoint Y ins0} ↦
        ‖ksKernel V (diracConfig x) (finsetConfig Y.1) (finsetConfig ∅)‖ₑ *
          finsetPow Ae Y.1)).trans ?_
    exact (ksKernel_alpha_tsum_le_dobrushinProd V A (Finset.notMem_empty x)).trans_eq
      (dobrushinProd_eq_gammaProd_of_diracConfig_zero V A x (hV0 x))
  exact hlhs_eq.le.trans (mul_le_mul_right ((hstep.trans (Finset.sum_le_sum hterm)).trans htsum) _)

/-- Lemma 5.3: if $V(\delta_y) = 0$ and $\zeta(y) \Gamma_A(y) \le A(y)$ everywhere for
$\zeta, A : \mathbb X \to \mathbb R_+$, then for every site $x \in \mathbb X$, the subset Ursell
series $\sum_{S \Subset \mathbb X : x \in S} \zeta^S |\varphi(S)|$ converges absolutely and is
bounded by $\zeta(x) \Gamma_A(x) \le A(x)$. -/
theorem dobrushin_sokal_subsets {X : Type*} {V : Potential X}
    (hV0 : ∀ y : X, V (diracConfig y) = 0) {ζ A : X → ℝ}
    (hζ : ∀ y : X, 0 ≤ ζ y) (hA : ∀ y : X, 0 ≤ A y)
    (hcond : ∀ y : X, ENNReal.ofReal (ζ y) * gammaProd V A y ≤ ENNReal.ofReal (A y)) (x : X) :
    (∑' S : {S : Finset X // x ∈ S},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
        ENNReal.ofReal (ζ x) * gammaProd V A x) ∧
    ENNReal.ofReal (ζ x) * gammaProd V A x ≤ ENNReal.ofReal (A x) ∧
    Summable (fun S : {S : Finset X // x ∈ S} ↦
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) ∧
    (∑' S : {S : Finset X // x ∈ S},
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) ≤ A x := by
  classical
  have henn : ∑' S : {S : Finset X // x ∈ S},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
      ENNReal.ofReal (ζ x) * gammaProd V A x := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun T ↦ ?_
    let F : Finset X := (T.biUnion Subtype.val).erase x
    have hxF : x ∉ F := Finset.notMem_erase x _
    let emb : T → F.powerset := fun S ↦ ⟨S.1.1.erase x, Finset.mem_powerset.mpr
      (Finset.erase_subset_erase x (Finset.subset_biUnion_of_mem Subtype.val S.2))⟩
    have hinj : Function.Injective emb := fun S₁ S₂ h ↦ Subtype.ext <| Subtype.ext <| by
      have heq := congrArg (fun U : F.powerset ↦ insert x U.1) h
      dsimp only [emb] at heq
      rwa [Finset.insert_erase S₁.1.2, Finset.insert_erase S₂.1.2] at heq
    have hT_le : ∑ S ∈ T, finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 *
          ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
        ∑ U ∈ F.powerset, finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) (insert x U) *
          ‖ursellFun V (finsetConfig (insert x U))‖ₑ := by
      rw [← Finset.sum_coe_sort T, ← Finset.sum_coe_sort F.powerset]
      refine Finset.sum_le_sum_of_injOn emb (fun _ _ _ _ h ↦ hinj h) (fun _ _ ↦ Finset.mem_univ _)
        (fun S _ ↦ ?_) (fun _ _ _ ↦ zero_le)
      dsimp only [emb]; rw [Finset.insert_erase S.1.2]
    exact hT_le.trans (ursell_finset_sum_le_mul_gammaProd hV0 hcond hxF)
  have hlt : (∑' S : {S : Finset X // x ∈ S},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ) < ⊤ :=
    (henn.trans (hcond x)).trans_lt ENNReal.ofReal_lt_top
  have hpow_nn : ∀ S : Finset X, 0 ≤ finsetPow ζ S := fun S ↦ by
    rw [finsetPow_def]; exact Finset.prod_nonneg fun y _ ↦ hζ y
  have hofReal_term : ∀ S : Finset X,
      ENNReal.ofReal (finsetPow ζ S * ‖ursellFun V (finsetConfig S)‖) =
        finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S * ‖ursellFun V (finsetConfig S)‖ₑ := fun S ↦ by
    rw [ENNReal.ofReal_mul (hpow_nn S), ofReal_norm, finsetPow_def, finsetPow_def,
      ENNReal.ofReal_prod_of_nonneg fun y _ ↦ hζ y]
  have hsum : Summable (fun S : {S : Finset X // x ∈ S} ↦
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) :=
    (ENNReal.summable_toReal hlt.ne).congr fun S ↦ by
      rw [← hofReal_term S.1, ENNReal.toReal_ofReal (mul_nonneg (hpow_nn S.1) (norm_nonneg _))]
  have hreal : ∑' S : {S : Finset X // x ∈ S},
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖ ≤ A x := by
    rw [← ENNReal.ofReal_le_ofReal_iff (hA x),
      ENNReal.ofReal_tsum_of_nonneg
        (fun S : {S : Finset X // x ∈ S} ↦ mul_nonneg (hpow_nn S.1) (norm_nonneg _)) hsum]
    simpa only [hofReal_term] using henn.trans (hcond x)
  exact ⟨henn, hcond x, hsum, hreal⟩

/-- Strict-superset version of Lemma 5.3 isolating the singleton $\{x\}$ contribution
$\zeta(x) |\varphi(\{x\})| = \zeta(x)$ under $V(\delta_x) = 0$:
$\sum_{S \Subset \mathbb X : \{x\} \subsetneq S} \zeta^S |\varphi(S)| \le
\zeta(x) (\Gamma_A(x) - 1)$. -/
theorem dobrushin_sokal_subsets_sdiff_singleton {X : Type*} {V : Potential X}
    (hV0 : ∀ y : X, V (diracConfig y) = 0) {ζ A : X → ℝ}
    (hζ : ∀ y : X, 0 ≤ ζ y) (hA : ∀ y : X, 0 ≤ A y)
    (hcond : ∀ y : X, ENNReal.ofReal (ζ y) * gammaProd V A y ≤ ENNReal.ofReal (A y)) (x : X) :
    (∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
        ENNReal.ofReal (ζ x) * (gammaProd V A x - 1)) ∧
    Summable (fun S : {S : Finset X // x ∈ S ∧ S ≠ {x}} ↦
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) ∧
    ENNReal.ofReal (∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) ≤
        ENNReal.ofReal (ζ x) * (gammaProd V A x - 1) := by
  classical
  obtain ⟨henn, _, hsum, _⟩ := dobrushin_sokal_subsets hV0 hζ hA hcond x
  let term : {S : Finset X // x ∈ S} → ℝ≥0∞ := fun S ↦
    finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ
  let b : {S : Finset X // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hb : term b = ENNReal.ofReal (ζ x) := by
    simp [b, term, finsetPow_singleton, finsetConfig_singleton, ursellFun_diracConfig, hV0 x]
  have hsplit : ENNReal.ofReal (ζ x) +
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ =
      ∑' S : {S : Finset X // x ∈ S}, term S := by
    let e : {S : Finset X // x ∈ S ∧ S ≠ {x}} ≃ {S : {S : Finset X // x ∈ S} // S ≠ b} :=
      { toFun := fun S ↦ ⟨⟨S.1, S.2.1⟩, fun h ↦
          S.2.2 (congrArg (fun T : {T : Finset X // x ∈ T} ↦ T.1) h)⟩
        invFun := fun S ↦ ⟨S.1.1, S.1.2, fun h ↦ S.2 (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hs := singleton_add_tsum_ne (i := b) (f := term)
    rw [hb, ← e.tsum_eq (fun S ↦ term S.1)] at hs
    exact hs
  have hle_sum : ENNReal.ofReal (ζ x) + ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
      ENNReal.ofReal (ζ x) + ENNReal.ofReal (ζ x) * (gammaProd V A x - 1) := by
    rw [hsplit, ← mul_one_add (ENNReal.ofReal (ζ x)),
      add_tsub_cancel_of_le (one_le_gammaProd V A x)]
    exact henn
  have hsub_enn : ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
      finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ ≤
      ENNReal.ofReal (ζ x) * (gammaProd V A x - 1) :=
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle_sum
  have hsub_sum : Summable (fun S : {S : Finset X // x ∈ S ∧ S ≠ {x}} ↦
      finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) :=
    hsum.comp_injective
      (i := fun S : {S : Finset X // x ∈ S ∧ S ≠ {x}} ↦ (⟨S.1, S.2.1⟩ : {S : Finset X // x ∈ S}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun T : {T : Finset X // x ∈ T} ↦ T.1) h)
  have hpow_nn : ∀ S : Finset X, 0 ≤ finsetPow ζ S := fun S ↦ by
    rw [finsetPow_def]; exact Finset.prod_nonneg fun y _ ↦ hζ y
  have hofReal_tsum : ENNReal.ofReal (∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        finsetPow ζ S.1 * ‖ursellFun V (finsetConfig S.1)‖) =
      ∑' S : {S : Finset X // x ∈ S ∧ S ≠ {x}},
        finsetPow (fun y ↦ ENNReal.ofReal (ζ y)) S.1 * ‖ursellFun V (finsetConfig S.1)‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun S : {S : Finset X // x ∈ S ∧ S ≠ {x}} ↦ mul_nonneg (hpow_nn S.1) (norm_nonneg _))
      hsub_sum]
    exact tsum_congr fun S ↦ by
      rw [ENNReal.ofReal_mul (hpow_nn S.1), ofReal_norm, finsetPow_def, finsetPow_def,
        ENNReal.ofReal_prod_of_nonneg fun y _ ↦ hζ y]
  exact ⟨hsub_enn, hsub_sum, hofReal_tsum ▸ hsub_enn⟩

end Papers.arxiv_2606_29404
