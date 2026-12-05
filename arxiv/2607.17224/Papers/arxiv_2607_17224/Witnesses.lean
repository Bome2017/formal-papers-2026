module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kui-Wang Choi, Minming Li, "Temporal Fair
   Division of Indivisible Goods with Structured Constraints", arXiv:2607.17224,
   https://arxiv.org/abs/2607.17224. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17224.BiValued
public import Papers.arxiv_2607_17224.Defs
public import Papers.arxiv_2607_17224.IdenticalDays
public import Papers.arxiv_2607_17224.IdenticalDaysAlg
public import Papers.arxiv_2607_17224.IdenticalValuation
public import Papers.arxiv_2607_17224.StrongBinary
public import Papers.arxiv_2607_17224.StrongBinaryAlg2

/-!
# Joint Non-Degenerate Intended-Domain Witnesses

Constructive, non-degenerate (`n ≥ 2`, `m ≥ 3`, `T ≥ 2`) joint-hypothesis witnesses confirming
non-vacuity of every structured constraint, fairness notion, positive theorem, impossibility
theorem, and counterexample in the `arxiv-2607.17224` formalization.

## Main results

* `witness_strongBinary_tefx_tmms`: non-degenerate 3-agent, 4-good, 4-round strong-binary
  instance jointly inhabiting `IsStrongBinary`, `IsComplete`, `IsTEFX`, and `IsTMMS`.
* `witness_identicalDays_separation`: non-degenerate 2-agent, 9-good, 3-round identical-days
  instance jointly inhabiting `IsIdenticalDays`, `IsIdenticalValuation`, `IsAlphaTEFX (1 / 2)`,
  and non-existence of exact `IsTEFX`.
* `witness_identicalValuation_separation`: non-degenerate 2-agent, 4-good, 4-round identical-
  valuation instance jointly inhabiting `IsIdenticalValuation`, the Algorithm 5 refutation, and
  a valid `(100 / 1000)`-TEFX allocation via `identicalValAlphaTEFXAlloc`.
* `witness_biValued_separation`: non-degenerate 2-agent, 3-good, 2-round bi-valued (`{1, 2}`)
  instance jointly inhabiting `IsBiValued 1 2`, `IsBiValuedInstance`, a valid `(1 / 2)`-TEFX
  allocation via Algorithm 6, and non-existence of `IsTMMS`.
* `witness_alg2_refutations`: joint witness that both Algorithm 2 refutations (non-TEFX output
  and non-termination) are inhabited on concrete strong-binary instances (`n ≥ 3, m ≥ 4`).
-/

public section

namespace Papers.arxiv_2607_17224

open Cslib.GameTheory.FairDivision.Indivisible

/-- Joint non-degenerate witness (`n = 3, m = 4, T = 4`) for Section 3: `alg2NotTEFXInstance`
satisfies `IsStrongBinary` and admits a complete allocation (via `thm_tefxbinval`) that is
simultaneously `TEFX` and `TMMS`. -/
theorem witness_strongBinary_tefx_tmms :
    ∃ (I : TemporalInstance 3 4 4 ℝ) (A : BundleAllocation 3 4),
      I.IsStrongBinary ∧ A.IsComplete ∧ I.IsTEFX A ∧ I.IsTMMS (by decide) A := by
  have hsb := alg2NotTEFXInstance_isStrongBinary
  obtain ⟨A, hcomp, hTEFX⟩ := thm_tefxbinval alg2NotTEFXInstance hsb
  exact ⟨alg2NotTEFXInstance, A, hsb, hcomp, hTEFX,
    isTMMS_of_isTEFX_of_strongBinary alg2NotTEFXInstance (by decide) hsb hcomp hTEFX⟩

/-- Joint non-degenerate witness (`n = 2, m = 9, T = 3`) for Section 4: `tefxIdenticalDaysInstance`
at `T = 3` satisfies `IsIdenticalDays` and `IsIdenticalValuation`, admits a complete `1/2`-TEFX
allocation (Theorem 3), and admits no complete exact `TEFX` allocation (Theorem 2). -/
theorem witness_identicalDays_separation :
    let I := tefxIdenticalDaysInstance 3
    I.IsIdenticalDays ∧ I.IsIdenticalValuation ∧
      (∃ A : BundleAllocation 2 9, A.IsComplete ∧ I.IsAlphaTEFX (1 / 2 : ℝ) A) ∧
      (¬ ∃ A : BundleAllocation 2 9, A.IsComplete ∧ I.IsTEFX A) := by
  have hid := (TemporalInstance.isIdenticalValuation_iff _).1
    (tefxIdenticalDaysInstance_isIdenticalValuation 3)
  refine ⟨tefxIdenticalDaysInstance_isIdenticalDays 3,
    tefxIdenticalDaysInstance_isIdenticalValuation 3,
    thm_atefxidenticaldays (tefxIdenticalDaysInstance 3)
      (tefxIdenticalDaysInstance_isIdenticalDays 3), ?_⟩
  rintro ⟨A, hcomp, hTEFX⟩
  rw [TemporalInstance.isTEFX_iff] at hTEFX
  have hd1 := lemma_tefxidenticaldays_d1 (T := 3) (by decide) hcomp (hTEFX ⟨0, by decide⟩)
  rcases hd1 with h0 | h1
  · have hd2 := lemma_tefxidenticaldays_d2 (T := 3) (by decide) hcomp h0 (hTEFX ⟨1, by decide⟩)
    exact lemma_tefxidenticaldays_d3 (T := 3) (by decide) hcomp h0 hd2 (hTEFX ⟨2, by decide⟩)
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let B : BundleAllocation 2 9 := A.relabel σ
    have hcompB : B.IsComplete := (BundleAllocation.isComplete_relabel σ).2 hcomp
    have hTEFXB : ∀ t : Fin 3, IsEFX (tefxIdenticalDaysInstance 3).val
        ((tefxIdenticalDaysInstance 3).prefixAlloc B t) := fun t i j g hg => by
      have hre : (tefxIdenticalDaysInstance 3).prefixAlloc B t =
          ((tefxIdenticalDaysInstance 3).prefixAlloc A t).relabel σ := by
        ext k x; simp [B]
      rw [hre] at hg ⊢
      have hle := hTEFX t (σ i) (σ j) g hg
      simp only [AdditiveValuation.toMonotoneValuation_val, BundleAllocation.relabel_bundle]
        at hle ⊢
      have hs (S : Finset (Fin 9)) :
          (tefxIdenticalDaysInstance 3).val.bundleVal i S =
            (tefxIdenticalDaysInstance 3).val.bundleVal (σ i) S :=
        Finset.sum_congr rfl fun x _ => hid x i (σ i)
      rw [hs, hs]
      exact hle
    have h0B : dayItem (T := 3) 0 0 (by decide) (by decide) ∈ B.bundle 0 ∧
        dayItem (T := 3) 0 1 (by decide) (by decide) ∈ B.bundle 0 ∧
        dayItem (T := 3) 0 2 (by decide) (by decide) ∈ B.bundle 1 := by
      simpa [B, σ] using h1
    have hd2 := lemma_tefxidenticaldays_d2 (T := 3) (by decide) hcompB h0B (hTEFXB ⟨1, by decide⟩)
    exact lemma_tefxidenticaldays_d3 (T := 3) (by decide) hcompB h0B hd2 (hTEFXB ⟨2, by decide⟩)

/-- Joint non-degenerate witness (`n = 2, m = 4, T = 4`) for Section 5: on `alg5Counterexample`
(`[0, 101, 100, 1000]`), `IsIdenticalValuation` holds with ratio `100 / 1000`, literal Algorithm 5
fails `(100 / 1000)`-TEFX, while the repaired linear-time `identicalValAlphaTEFXAlloc` outputs a
complete `(100 / 1000)`-TEFX allocation. -/
theorem witness_identicalValuation_separation :
    let I := alg5Counterexample
    I.IsIdenticalValuation ∧
      ¬ I.IsAlphaTEFX (100 / 1000 : ℝ) (alg5Alloc I (by decide)) ∧
      ((identicalValAlphaTEFXAlloc I (by decide)).IsComplete ∧
        I.IsAlphaTEFX (100 / 1000 : ℝ) (identicalValAlphaTEFXAlloc I (by decide))) := by
  obtain ⟨hid, hα, hnot⟩ := alg5_not_alphaTEFX_counterexample
  have hok := isAlphaTEFX_identicalValAlphaTEFXAlloc (I := alg5Counterexample) (by decide) hid
    alg5Counterexample_exists_pos
  rw [hα] at hnot hok
  exact ⟨hid, hnot, isComplete_identicalValAlphaTEFXAlloc alg5Counterexample (by decide), hok⟩

/-- Joint non-degenerate witness (`n = 2, m = 3, T = 2`) for Section 6: `tmmsIdenticalValInstance 2`
satisfies `IsBiValued 1 2` and `IsIdenticalValuation`, admits a complete `(1 / 2)`-TEFX allocation
via Algorithm 6 (`biValuedRoundRobinAlloc`), and admits no complete `TMMS` allocation. -/
theorem witness_biValued_separation :
    let I := tmmsIdenticalValInstance 2 le_rfl
    I.IsBiValued 1 2 ∧ I.IsBiValuedInstance ∧ I.IsIdenticalValuation ∧
      ((biValuedRoundRobinAlloc I (by decide)).IsComplete ∧
        I.IsAlphaTEFX (1 / 2 : ℝ) (biValuedRoundRobinAlloc I (by decide))) ∧
      (¬ ∃ A : BundleAllocation 2 3, A.IsComplete ∧ I.IsTMMS (by decide) A) :=
  ⟨tmmsIdenticalValInstance_isBiValued 2 le_rfl,
    (TemporalInstance.isBiValuedInstance_iff _).2
      ⟨1, 2, tmmsIdenticalValInstance_isBiValued 2 le_rfl⟩,
    tmmsIdenticalValInstance_isIdenticalValuation 2 le_rfl,
    ⟨isComplete_biValuedRoundRobinAlloc (tmmsIdenticalValInstance 2 le_rfl) (by decide),
      isAlphaTEFX_biValuedRoundRobinAlloc (by decide)
        (tmmsIdenticalValInstance_isBiValued 2 le_rfl)⟩,
    not_exists_tmms_tmmsIdenticalValInstance 2 le_rfl⟩

/-- Joint witness confirming both Algorithm 2 refutations (non-TEFX termination and 12-step
non-termination) are inhabited on concrete strong-binary unit-round instances (`n = 3, m = 4`
and `n = 4, m = 7`). -/
theorem witness_alg2_refutations (req : Bool) :
    (alg2NotTEFXInstance.IsStrongBinary ∧
      ∃ s : Alg2State 3 4,
        (alg2Step alg2NotTEFXInstance.val req)^[5] (Alg2State.init 3 4) = s ∧
        s.round = 4 ∧ ¬ alg2NotTEFXInstance.IsTEFX s.toAlloc) ∧
    (alg2LoopInstance.IsStrongBinary ∧
      ∀ k : ℕ, ((alg2Step alg2LoopInstance.val req)^[k] (Alg2State.init 4 7)).round < 7) := by
  obtain ⟨hsb1, hst1, hnot1⟩ := alg2_not_tefx_counterexample req
  obtain ⟨hsb2, hloop2⟩ := alg2_nontermination_counterexample req
  exact ⟨⟨hsb1, _, rfl, hst1, hnot1⟩, ⟨hsb2, hloop2⟩⟩

end Papers.arxiv_2607_17224
