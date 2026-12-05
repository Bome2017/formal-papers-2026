module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chencheng Zhang, "A note on inverse limits
   of injective modules", arXiv:2609.36089, https://arxiv.org/abs/2609.36089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_36089/README.md.
-/

public import Papers.arxiv_2609_36089.DedekindStabilization

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.List.TFAE
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Dedekind Domains II: Uncountable Spectrum Obstruction and the Dedekind Criterion

Following Section 3.2 of Chencheng Zhang, *A note on inverse limits of injective modules*
(`arXiv:2609.36089`), this module completes the Dedekind-domain characterization:

1. **Proposition 3.6**: for any Dedekind domain `R` with fraction field `K`, the module
   `B = R^ω + K^{(ω)} ≤ K^ω` (`eventualIntegerSubmodule R K`) belongs to `𝓛_R`. When
   `PrimeSpectrum R` is uncountable, `Ext¹_R(K, B)` is nontrivial, so `B ∈ 𝓛_R ⊆ 𝓒_R` is not
   cotorsion and `Cot(R) ⊂ 𝓒_R` strictly.
2. **Proposition 3.7**: over a Dedekind domain `R` with
   fraction field `K`, `𝓒_R = Cot(R)` if and only if `#(PrimeSpectrum R) ≤ ℵ₀`, if and only if `K`
   is at most countably generated over `R`.

## Main declarations

- `Papers.arxiv_2609_36089.seqAlgebraMap`,
  `Papers.arxiv_2609_36089.finsuppToSeq`,
  `Papers.arxiv_2609_36089.eventualIntegerSubmodule`,
  `Papers.arxiv_2609_36089.mem_eventualIntegerSubmodule_iff`
- `Papers.arxiv_2609_36089.eventualIntegerSubmodule_mem_classL`,
  `Papers.arxiv_2609_36089.not_subsingleton_ext_one_fractionRing_eventualIntegerSubmodule`,
  `Papers.arxiv_2609_36089.exists_mem_classC_and_not_isCotorsion_of_uncountable_primeSpectrum`
  (Proposition 3.6)
- `Papers.arxiv_2609_36089.dedekind_classC_eq_cotorsion_tfae`,
  `Papers.arxiv_2609_36089.dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0`,
  `Papers.arxiv_2609_36089.dedekind_classC_eq_cotorsion_iff_countable_span_fractionRing`
  (Proposition 3.7)
-/

public section

noncomputable section

namespace Papers.arxiv_2609_36089

open CategoryTheory
open scoped Cardinal nonZeroDivisors

universe u

/-! ### Proposition 3.6: Uncountable Spectrum Counterexample `B = R^ω + K^{(ω)}` -/

section Proposition36

/-- Coordinatewise `R`-linear inclusion `R^ω →ₗ[R] K^ω` (`inverse_limits_note.tex:L425`). -/
@[expose] def seqAlgebraMap (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    (ℕ → R) →ₗ[R] (ℕ → K) :=
  LinearMap.pi fun n : ℕ ↦ (Algebra.linearMap R K).comp (LinearMap.proj n)

/-- Coordinatewise `R`-linear inclusion `K^{(ω)} →ₗ[R] K^ω` (`inverse_limits_note.tex:L425`). -/
@[expose] def finsuppToSeq (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    (ℕ →₀ K) →ₗ[R] (ℕ → K) where
  toFun u n := u n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `R`-submodule `B = R^ω + K^{(ω)} ≤ K^ω` of sequences of elements of `K` that eventually
lie in the image of `R` (`\label{prop:uncountable-spectrum}`, `inverse_limits_note.tex:L425`). -/
@[expose] def eventualIntegerSubmodule (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    Submodule R (ℕ → K) :=
  LinearMap.range (seqAlgebraMap R K) ⊔ LinearMap.range (finsuppToSeq R K)

/-- Characterization of `B = R^ω + K^{(ω)}`: a sequence `x : ℕ → K` belongs to
`eventualIntegerSubmodule R K` if and only if only finitely many coordinates lie outside `R`. -/
theorem mem_eventualIntegerSubmodule_iff {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (x : ℕ → K) :
    x ∈ eventualIntegerSubmodule R K ↔
      { n : ℕ | x n ∉ Set.range (algebraMap R K) }.Finite := by
  classical
  constructor
  · intro hx
    rcases Submodule.mem_sup.mp hx with ⟨y, ⟨rSeq, rfl⟩, z, ⟨u, rfl⟩, rfl⟩
    refine u.support.finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hun0
    apply hn
    refine ⟨rSeq n, ?_⟩
    change algebraMap R K (rSeq n) = algebraMap R K (rSeq n) + u n
    rw [hun0, add_zero]
  · intro hfin
    let S : Finset ℕ := hfin.toFinset
    have hmemR : ∀ n : ℕ, n ∉ S → ∃ r : R, algebraMap R K r = x n := fun n hn ↦ by
      by_contra hno
      exact hn (hfin.mem_toFinset.mpr hno)
    choose rFun hrFun using hmemR
    let rSeq : ℕ → R := fun n ↦ if hn : n ∈ S then 0 else rFun n hn
    let u : ℕ →₀ K :=
      Finsupp.onFinset S (fun n ↦ if n ∈ S then x n else 0) fun n hn ↦ by
        by_contra hnS
        exact hn (by simp [hnS])
    refine Submodule.mem_sup.mpr ⟨seqAlgebraMap R K rSeq, ⟨rSeq, rfl⟩,
      finsuppToSeq R K u, ⟨u, rfl⟩, funext fun n ↦ ?_⟩
    change algebraMap R K (rSeq n) + u n = x n
    rw [Finsupp.onFinset_apply]
    by_cases hnS : n ∈ S
    · simp [rSeq, hnS]
    · simp [rSeq, hnS, hrFun n hnS]

/-- **Proposition 3.6, part 1** (`\label{prop:uncountable-spectrum}`,
`inverse_limits_note.tex:L425-433`): over any Dedekind domain `R` with fraction field `K`, the
submodule `B = R^ω + K^{(ω)} ≤ K^ω` belongs to `𝓛_R`. -/
theorem eventualIntegerSubmodule_mem_classL {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsCountableSurjectiveInjectiveLimit R (eventualIntegerSubmodule R K) := by
  classical
  let R_sub : Submodule R K := LinearMap.range (Algebra.linearMap R K)
  let Q_mod : Type u := K ⧸ R_sub
  have hDivK : ∀ r : R, r ≠ 0 → ∀ y : K, ∃ x : K, r • x = y :=
    divisible_of_fractionRing_module (R := R) (K := K) (V := K)
  have hDivQ : ∀ r : R, r ≠ 0 → ∀ q : Q_mod, ∃ p : Q_mod, r • p = q :=
    divisible_quotient hDivK R_sub
  let TailIdx : ℕ → Type u := fun n ↦ ULift.{u} { m : ℕ // n ≤ m }
  let I_B : ℕ → Type u := fun n ↦ (Fin n → K) × (TailIdx n →₀ Q_mod)
  have hInjB : ∀ n : ℕ, Module.Injective R (I_B n) := fun n ↦
    injective_of_divisible_of_isDedekindDomain
      (divisible_prod (divisible_pi hDivK) (divisible_finsupp hDivQ))
  let incIdx : ∀ n : ℕ, TailIdx (n + 1) → TailIdx n :=
    fun _ m ↦ ⟨⟨m.down.1, Nat.le_of_succ_le m.down.2⟩⟩
  have hinc_inj : ∀ n : ℕ, Function.Injective (incIdx n) := by
    rintro n ⟨⟨m₁, _⟩⟩ ⟨⟨m₂, _⟩⟩ h
    have hm : m₁ = m₂ := congrArg (fun z : TailIdx n ↦ z.down.1) h
    subst hm
    rfl
  let shiftTailFun : ∀ n : ℕ, (TailIdx (n + 1) →₀ Q_mod) → (TailIdx n →₀ Q_mod) := fun n u ↦
    Finsupp.onFinset (u.support.image (incIdx n))
      (fun m ↦ if hm1 : n + 1 ≤ m.down.1 then u ⟨⟨m.down.1, hm1⟩⟩ else 0)
      fun m hm ↦ by
        by_cases hm1 : n + 1 ≤ m.down.1
        · simp only [hm1, ↓reduceDIte] at hm
          exact Finset.mem_image.mpr ⟨⟨⟨m.down.1, hm1⟩⟩, Finsupp.mem_support_iff.mpr hm, rfl⟩
        · exact False.elim (hm (by simp only [hm1, ↓reduceDIte]))
  let p_B : ∀ n : ℕ, I_B (n + 1) →ₗ[R] I_B n := fun n ↦
    { toFun := fun z ↦
        (Fin.init z.1,
          shiftTailFun n z.2 +
            Finsupp.single (⟨⟨n, le_rfl⟩⟩ : TailIdx n) (R_sub.mkQ (z.1 (Fin.last n))))
      map_add' := fun z₁ z₂ ↦ Prod.ext (funext fun _ ↦ rfl) (by
        apply Finsupp.ext
        intro m
        let idx0 : TailIdx n := ⟨⟨n, le_rfl⟩⟩
        change (shiftTailFun n (z₁.2 + z₂.2) +
            Finsupp.single idx0 (R_sub.mkQ (z₁.1 (Fin.last n) + z₂.1 (Fin.last n)))) m =
          (shiftTailFun n z₁.2 + Finsupp.single idx0 (R_sub.mkQ (z₁.1 (Fin.last n)))) m +
            (shiftTailFun n z₂.2 + Finsupp.single idx0 (R_sub.mkQ (z₂.1 (Fin.last n)))) m
        dsimp only [shiftTailFun]
        simp only [Finsupp.add_apply, Finsupp.onFinset_apply, map_add, Finsupp.single_add]
        by_cases hm1 : n + 1 ≤ m.down.1
        · simp only [hm1, ↓reduceDIte]
          abel
        · simp only [hm1, ↓reduceDIte]
          abel)
      map_smul' := fun r z ↦ Prod.ext (funext fun _ ↦ rfl) (by
        apply Finsupp.ext
        intro m
        let idx0 : TailIdx n := ⟨⟨n, le_rfl⟩⟩
        change (shiftTailFun n (r • z.2) +
            Finsupp.single idx0 (R_sub.mkQ (r • z.1 (Fin.last n)))) m =
          r • ((shiftTailFun n z.2 + Finsupp.single idx0 (R_sub.mkQ (z.1 (Fin.last n)))) m)
        dsimp only [shiftTailFun]
        simp only [Finsupp.add_apply, Finsupp.onFinset_apply, map_smul, smul_add,
          ← Finsupp.smul_single, Finsupp.smul_apply]
        by_cases hm1 : n + 1 ≤ m.down.1
        · simp only [hm1, ↓reduceDIte]
        · simp only [hm1, ↓reduceDIte, smul_zero]) }
  have hp_surj : ∀ n : ℕ, Function.Surjective (p_B n) := fun n ⟨g, v⟩ ↦ by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective R_sub (v ⟨⟨n, le_rfl⟩⟩)
    have hfin_pre : { m : TailIdx (n + 1) | v (incIdx n m) ≠ 0 }.Finite :=
      (v.support.finite_toSet.preimage (hinc_inj n).injOn).subset fun m hm ↦ by
        change incIdx n m ∈ (v.support : Set (TailIdx n))
        exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hm)
    let u : TailIdx (n + 1) →₀ Q_mod :=
      Finsupp.onFinset hfin_pre.toFinset (fun m ↦ v (incIdx n m))
        fun _ hm ↦ hfin_pre.mem_toFinset.mpr hm
    let fSnoc : Fin (n + 1) → K := fun i ↦ if hi : i.1 < n then g ⟨i.1, hi⟩ else y
    have hf_init : Fin.init fSnoc = g := funext fun i ↦ by
      change (if hi : i.1 < n then g ⟨i.1, hi⟩ else y) = g i
      simp only [i.2, ↓reduceDIte, Fin.eta]
    have hf_last : fSnoc (Fin.last n) = y := by
      change (if hi : n < n then g ⟨n, hi⟩ else y) = y
      simp only [lt_irrefl, ↓reduceDIte]
    refine ⟨(fSnoc, u), Prod.ext hf_init ?_⟩
    apply Finsupp.ext
    rintro ⟨⟨m, hm⟩⟩
    change (shiftTailFun n u +
      Finsupp.single (⟨⟨n, le_rfl⟩⟩ : TailIdx n) (R_sub.mkQ (fSnoc (Fin.last n))))
        (⟨⟨m, hm⟩⟩ : TailIdx n) = v ⟨⟨m, hm⟩⟩
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply, hf_last]
    have hmk_y : R_sub.mkQ y = v ⟨⟨n, le_rfl⟩⟩ := hy
    rw [hmk_y]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hnot : ¬ n + 1 ≤ n := by omega
      simp only [hnot, ↓reduceDIte, zero_add, Finsupp.single_eq_same]
    · have hm1 : n + 1 ≤ m := hlt
      have hne : (⟨⟨n, le_rfl⟩⟩ : TailIdx n) ≠ ⟨⟨m, hm⟩⟩ := fun h ↦ by
        have hnm : n = m := congrArg (fun z : TailIdx n ↦ z.down.1) h
        omega
      simp only [hm1, ↓reduceDIte]
      rw [Finsupp.onFinset_apply, Finsupp.single_eq_of_ne' hne, add_zero]
  let B := eventualIntegerSubmodule R K
  let tailOfB : ∀ (b : B) (n : ℕ), TailIdx n →₀ Q_mod := fun b n ↦
    let hfinB : { k : ℕ | R_sub.mkQ (b.1 k) ≠ 0 }.Finite := by
      refine ((mem_eventualIntegerSubmodule_iff b.1).mp b.2).subset fun k hk ⟨r, hr⟩ ↦ hk ?_
      exact (Submodule.Quotient.mk_eq_zero R_sub).mpr ⟨r, hr⟩
    let projNat : TailIdx n → ℕ := fun m ↦ m.down.1
    have hproj_inj : Function.Injective projNat := by
      rintro ⟨⟨m₁, _⟩⟩ ⟨⟨m₂, _⟩⟩ h
      dsimp only [projNat] at h
      subst h
      rfl
    let hfinT : { m : TailIdx n | R_sub.mkQ (b.1 m.down.1) ≠ 0 }.Finite :=
      hfinB.preimage hproj_inj.injOn
    Finsupp.onFinset hfinT.toFinset (fun m ↦ R_sub.mkQ (b.1 m.down.1))
      fun _ hm ↦ hfinT.mem_toFinset.mpr hm
  let toLim : B →ₗ[R] towerLimitSubmodule p_B :=
    { toFun := fun b ↦
        ⟨fun n ↦ (fun i : Fin n ↦ b.1 i.1, tailOfB b n), fun n ↦ Prod.ext
          (funext fun _ ↦ rfl)
          (by
            apply Finsupp.ext
            rintro ⟨⟨m, hm⟩⟩
            change (shiftTailFun n (tailOfB b (n + 1)) +
              Finsupp.single (⟨⟨n, le_rfl⟩⟩ : TailIdx n) (R_sub.mkQ (b.1 n)))
                (⟨⟨m, hm⟩⟩ : TailIdx n) = tailOfB b n ⟨⟨m, hm⟩⟩
            rw [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply, Finsupp.onFinset_apply]
            rcases eq_or_lt_of_le hm with rfl | hlt
            · have hnot : ¬ n + 1 ≤ n := by omega
              simp only [hnot, ↓reduceDIte, zero_add, Finsupp.single_eq_same]
            · have hm1 : n + 1 ≤ m := hlt
              have hne : (⟨⟨n, le_rfl⟩⟩ : TailIdx n) ≠ ⟨⟨m, hm⟩⟩ := fun h ↦ by
                have hnm : n = m := congrArg (fun z : TailIdx n ↦ z.down.1) h
                omega
              simp only [hm1, ↓reduceDIte]
              rw [Finsupp.onFinset_apply, Finsupp.single_eq_of_ne' hne, add_zero])⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (funext fun n ↦ Prod.ext rfl (by
        apply Finsupp.ext
        intro m
        simp [tailOfB]))
      map_smul' := fun r b ↦ Subtype.ext (funext fun n ↦ Prod.ext rfl (by
        apply Finsupp.ext
        intro m
        simp [tailOfB])) }
  have hthread_eq : ∀ (t : towerLimitSubmodule p_B),
      (∀ n : ℕ, ∀ i : Fin n, (t.1 n).1 i = (t.1 (i.1 + 1)).1 (Fin.last i.1)) ∧
      (∀ n m : ℕ, (hm : n ≤ m) →
        (t.1 n).2 ⟨⟨m, hm⟩⟩ = R_sub.mkQ ((t.1 (m + 1)).1 (Fin.last m))) := fun t ↦ by
    have hfst_step : ∀ (k m : ℕ) (hkm : k < m),
        (t.1 m).1 ⟨k, hkm⟩ = (t.1 (k + 1)).1 (Fin.last k) := by
      intro k m hkm
      induction m with
      | zero => exact absurd hkm (Nat.not_lt_zero _)
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hlt
        · rfl
        · have hstep : Fin.init (t.1 (m + 1)).1 = (t.1 m).1 := congrArg Prod.fst (t.2 m)
          have hk : (t.1 (m + 1)).1 ⟨k, hkm⟩ = (t.1 m).1 ⟨k, hlt⟩ :=
            congrFun hstep ⟨k, hlt⟩
          exact hk.trans (ih hlt)
    refine ⟨fun n i ↦ hfst_step i.1 n i.2, ?_⟩
    have hsnd_step : ∀ (k m : ℕ) (hkm : k < m),
        (t.1 k).2 ⟨⟨m, Nat.le_of_lt hkm⟩⟩ = (t.1 (k + 1)).2 ⟨⟨m, hkm⟩⟩ := fun k m hkm ↦ by
      have hstep := DFunLike.congr_fun (congrArg Prod.snd (t.2 k)) ⟨⟨m, Nat.le_of_lt hkm⟩⟩
      change (shiftTailFun k (t.1 (k + 1)).2 +
        Finsupp.single (⟨⟨k, le_rfl⟩⟩ : TailIdx k) (R_sub.mkQ ((t.1 (k + 1)).1 (Fin.last k))))
          (⟨⟨m, Nat.le_of_lt hkm⟩⟩ : TailIdx k) = (t.1 k).2 ⟨⟨m, Nat.le_of_lt hkm⟩⟩ at hstep
      have hm1 : k + 1 ≤ m := hkm
      have hne : (⟨⟨k, le_rfl⟩⟩ : TailIdx k) ≠ ⟨⟨m, Nat.le_of_lt hkm⟩⟩ := fun h ↦ by
        have hkm' : k = m := congrArg (fun z : TailIdx k ↦ z.down.1) h
        omega
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply,
        Finsupp.single_eq_of_ne' hne, add_zero] at hstep
      simp only [hm1, ↓reduceDIte] at hstep
      exact hstep.symm
    have hsnd_diag : ∀ m : ℕ,
        (t.1 m).2 ⟨⟨m, le_rfl⟩⟩ = R_sub.mkQ ((t.1 (m + 1)).1 (Fin.last m)) := fun m ↦ by
      have hstep := DFunLike.congr_fun (congrArg Prod.snd (t.2 m)) ⟨⟨m, le_rfl⟩⟩
      change (shiftTailFun m (t.1 (m + 1)).2 +
        Finsupp.single (⟨⟨m, le_rfl⟩⟩ : TailIdx m) (R_sub.mkQ ((t.1 (m + 1)).1 (Fin.last m))))
          (⟨⟨m, le_rfl⟩⟩ : TailIdx m) = (t.1 m).2 ⟨⟨m, le_rfl⟩⟩ at hstep
      have hnot : ¬ m + 1 ≤ m := by omega
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply, Finsupp.single_eq_same] at hstep
      simp only [hnot, ↓reduceDIte, zero_add] at hstep
      exact hstep.symm
    intro n m hm
    have hwalk : ∀ (k : ℕ) (hnk : n ≤ k) (hkm : k ≤ m),
        (t.1 k).2 ⟨⟨m, hkm⟩⟩ = (t.1 n).2 ⟨⟨m, hm⟩⟩ := by
      intro k hnk hkm
      induction k with
      | zero =>
        obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnk
        rfl
      | succ k ihk =>
        rcases eq_or_lt_of_le hnk with rfl | h_lt
        · rfl
        · have hnk' : n ≤ k := Nat.le_of_lt_succ h_lt
          exact (hsnd_step k m hkm).symm.trans (ihk hnk' (Nat.le_of_lt hkm))
    exact (hwalk m hm le_rfl).symm.trans (hsnd_diag m)
  let fromLim : towerLimitSubmodule p_B →ₗ[R] B :=
    { toFun := fun t ↦
        ⟨fun m ↦ (t.1 (m + 1)).1 (Fin.last m), by
          rw [mem_eventualIntegerSubmodule_iff]
          have hfin0 : { x : TailIdx 0 | (t.1 0).2 x ≠ 0 }.Finite :=
            ((t.1 0).2.support.finite_toSet).subset fun x hx ↦
              Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hx)
          have hinj0 : Function.Injective (fun m : ℕ ↦ (⟨⟨m, Nat.zero_le m⟩⟩ : TailIdx 0)) :=
            fun _ _ h ↦ congrArg (fun z : TailIdx 0 ↦ z.down.1) h
          refine (hfin0.preimage hinj0.injOn).subset fun m hm ↦ ?_
          change (t.1 0).2 ⟨⟨m, Nat.zero_le m⟩⟩ ≠ 0
          rw [(hthread_eq t).2 0 m (Nat.zero_le m)]
          intro hmk0
          obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero R_sub).mp hmk0
          exact hm ⟨r, hr⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eBLim : B ≃ₗ[R] towerLimitSubmodule p_B :=
    LinearEquiv.ofLinearMap toLim fromLim
      (LinearMap.ext fun t ↦ by
        obtain ⟨hfst, hsnd⟩ := hthread_eq t
        apply Subtype.ext
        funext n
        refine Prod.ext (funext fun i ↦ (hfst n i).symm) ?_
        apply Finsupp.ext
        rintro ⟨⟨m, hm⟩⟩
        change tailOfB (fromLim t) n ⟨⟨m, hm⟩⟩ = (t.1 n).2 ⟨⟨m, hm⟩⟩
        rw [Finsupp.onFinset_apply]
        exact (hsnd n m hm).symm)
      (LinearMap.ext fun b ↦ Subtype.ext (funext fun m ↦ rfl))
  exact isCountableSurjectiveInjectiveLimit_iff_exists_tower.mpr
    ⟨I_B, inferInstance, inferInstance, hInjB, p_B, hp_surj, ⟨eBLim⟩⟩

private def intRangeSubmodule (R K : Type u) [CommRing R] [Field K] [Algebra R K] :
    Submodule R K where
  carrier := Set.range (algebraMap R K)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂]⟩
  smul_mem' := fun c _ ⟨r, hr⟩ ↦ ⟨c * r, by rw [Algebra.smul_def, map_mul, hr]⟩

private def primeInvUnion {R : Type u} (K : Type u) [CommRing R] [Field K] [Algebra R K]
    (p : Ideal R) : Submodule R K where
  carrier := { x : K | ∃ m : ℕ, ∀ y ∈ p ^ m,
    algebraMap R K y * x ∈ Set.range (algebraMap R K) }
  zero_mem' := ⟨0, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := fun {x₁ x₂} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
    ⟨max m₁ m₂, fun y hy ↦ by
      obtain ⟨r₁, hr₁⟩ := hm₁ y (Ideal.pow_le_pow_right (le_max_left m₁ m₂) hy)
      obtain ⟨r₂, hr₂⟩ := hm₂ y (Ideal.pow_le_pow_right (le_max_right m₁ m₂) hy)
      exact ⟨r₁ + r₂, by rw [map_add, mul_add, hr₁, hr₂]⟩⟩
  smul_mem' := fun r {x} ⟨m, hm⟩ ↦
    ⟨m, fun y hy ↦ by
      obtain ⟨t, ht⟩ := hm y hy
      refine ⟨r * t, ?_⟩
      rw [Algebra.smul_def, map_mul, ht]
      ring⟩

private theorem eventual_mem_prime_of_extension {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : PrimeSpectrum R) (hp0 : p.asIdeal ≠ ⊥)
    (b : eventualIntegerSubmodule R K)
    (h : primeInvUnion K p.asIdeal →ₗ[R] eventualIntegerSubmodule R K)
    (h1 : h ⟨1, 0, fun y _ ↦ ⟨y, (mul_one _).symm⟩⟩ = b) :
    ∃ N : ℕ, ∀ n ≥ N, b.1 n ∈ algebraMap R K '' (p.asIdeal : Set R) := by
  have hpMax : p.asIdeal.IsMaximal := p.isPrime.isMaximal hp0
  obtain ⟨z, hz_inv, hz_not1⟩ :=
    FractionalIdeal.exists_notMem_one_of_ne_bot (K := K) hp0 hpMax.ne_top
  have hp_frac_ne : (p.asIdeal : FractionalIdeal R⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hp0
  have hz_mem_T : z ∈ primeInvUnion K p.asIdeal := by
    refine ⟨1, fun y hy ↦ ?_⟩
    rw [pow_one] at hy
    have hmul1 : z * algebraMap R K y ∈ (1 : FractionalIdeal R⁰ K) :=
      (FractionalIdeal.mem_inv_iff hp_frac_ne).mp hz_inv (algebraMap R K y)
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hy)
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hmul1
    exact ⟨t, ht.trans (mul_comm _ _)⟩
  let z' : primeInvUnion K p.asIdeal := ⟨z, hz_mem_T⟩
  obtain ⟨d, hd_mem, hd0⟩ := p.asIdeal.ne_bot_iff.mp hp0
  have hd_prod : z * algebraMap R K d ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff hp_frac_ne).mp hz_inv (algebraMap R K d)
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hd_mem)
  obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hd_prod
  let oneT : primeInvUnion K p.asIdeal := ⟨1, 0, fun y _ ↦ ⟨y, (mul_one _).symm⟩⟩
  have hdz : d • z' = t • oneT := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def]
    change algebraMap R K d * z = algebraMap R K t * 1
    rw [mul_one, mul_comm, ht]
  have hh_coord : ∀ n : ℕ, (h z').1 n = z * b.1 n := fun n ↦ by
    have hdK_ne : algebraMap R K d ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hd0
    apply mul_left_cancel₀ hdK_ne
    have hmap := congrFun (congrArg Subtype.val (congrArg h hdz)) n
    rw [map_smul, map_smul, h1, Submodule.coe_smul, Submodule.coe_smul,
      Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def] at hmap
    rw [hmap, ht, mul_comm z _, mul_assoc]
  let colonIdeal : Ideal R :=
    { carrier := { r : R | algebraMap R K r * z ∈ Set.range (algebraMap R K) }
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {r₁ r₂} ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦
        ⟨u₁ + u₂, by rw [map_add, map_add, add_mul, hu₁, hu₂]⟩
      smul_mem' := fun c {r} ⟨u, hu⟩ ↦ ⟨c * u, by
        change algebraMap R K (c * u) = algebraMap R K (c * r) * z
        rw [map_mul, map_mul, mul_assoc, hu]⟩ }
  have hp_le_colon : p.asIdeal ≤ colonIdeal := fun r hr ↦ by
    have h1' : z * algebraMap R K r ∈ (1 : FractionalIdeal R⁰ K) :=
      (FractionalIdeal.mem_inv_iff hp_frac_ne).mp hz_inv (algebraMap R K r)
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr)
    obtain ⟨u, hu⟩ := (FractionalIdeal.mem_one_iff R⁰).mp h1'
    exact ⟨u, hu.trans (mul_comm _ _)⟩
  have hcolon_ne_top : colonIdeal ≠ ⊤ := fun htop ↦ by
    have h1_mem : (1 : R) ∈ colonIdeal := htop.symm ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := h1_mem
    rw [map_one, one_mul] at hu
    exact hz_not1 ((FractionalIdeal.mem_one_iff R⁰).mpr ⟨u, hu⟩)
  have hcolon_eq : colonIdeal = p.asIdeal :=
    (hpMax.eq_of_le hcolon_ne_top hp_le_colon).symm
  have hfin_b : { n : ℕ | b.1 n ∉ Set.range (algebraMap R K) }.Finite :=
    (mem_eventualIntegerSubmodule_iff b.1).mp b.2
  have hfin_hz : { n : ℕ | (h z').1 n ∉ Set.range (algebraMap R K) }.Finite :=
    (mem_eventualIntegerSubmodule_iff (h z').1).mp (h z').2
  let Sbad : Finset ℕ := (hfin_b.union hfin_hz).toFinset
  refine ⟨Sbad.sup id + 1, fun n hn ↦ ?_⟩
  have hn_not : n ∉ Sbad := fun hmem ↦ by
    have hle : n ≤ Sbad.sup id := Finset.le_sup (f := id) hmem
    omega
  have hn_not_union :
      n ∉ { k : ℕ | b.1 k ∉ Set.range (algebraMap R K) } ∪
        { k : ℕ | (h z').1 k ∉ Set.range (algebraMap R K) } :=
    fun hm ↦ hn_not ((hfin_b.union hfin_hz).mem_toFinset.mpr hm)
  have hbn_R : b.1 n ∈ Set.range (algebraMap R K) := by
    by_contra hnb
    exact hn_not_union (Or.inl hnb)
  have hhzn_R : (h z').1 n ∈ Set.range (algebraMap R K) := by
    by_contra hnhz
    exact hn_not_union (Or.inr hnhz)
  obtain ⟨r, hr⟩ := hbn_R
  have hr_colon : r ∈ colonIdeal := by
    change algebraMap R K r * z ∈ Set.range (algebraMap R K)
    rw [mul_comm, hr, ← hh_coord n]
    exact hhzn_R
  exact ⟨r, hcolon_eq ▸ hr_colon, hr⟩

/-- **Proposition 3.6, part 2** (`\label{prop:uncountable-spectrum}`,
`inverse_limits_note.tex:L424-484`): over a Dedekind domain `R` with
uncountable prime spectrum and fraction field `K`, `Ext¹_R(K, B)` is nontrivial for
`B = eventualIntegerSubmodule R K`. -/
theorem not_subsingleton_ext_one_fractionRing_eventualIntegerSubmodule {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hUncnt : ¬ #(PrimeSpectrum R) ≤ ℵ₀) :
    ¬ Subsingleton
      (Abelian.Ext.{u} (ModuleCat.of R K) (ModuleCat.of R (eventualIntegerSubmodule R K)) 1) := by
  classical
  intro hSub
  have hNotCntSpec : ¬ Countable (PrimeSpectrum R) :=
    fun hc ↦ hUncnt (Cardinal.mk_le_aleph0_iff.mpr hc)
  let Ω := { p : PrimeSpectrum R // p.asIdeal ≠ ⊥ }
  have hNotCntΩ : ¬ Countable Ω := fun hcΩ ↦ by
    apply hNotCntSpec
    have hset : ({ p : PrimeSpectrum R | p.asIdeal ≠ ⊥ }).Countable := Set.countable_coe_iff.mpr hcΩ
    have hbot : ({ p : PrimeSpectrum R | p.asIdeal = ⊥ }).Subsingleton := fun _ hp₁ _ hp₂ ↦
      PrimeSpectrum.ext (hp₁.trans hp₂.symm)
    have huniv : (Set.univ : Set (PrimeSpectrum R)).Countable := by
      have heq : (Set.univ : Set (PrimeSpectrum R)) =
          { p | p.asIdeal = ⊥ } ∪ { p | p.asIdeal ≠ ⊥ } := by
        ext p; simp [em]
      rw [heq]
      exact hbot.countable.union hset
    exact Set.countable_univ_iff.mp huniv
  have hΩ_ne : Nonempty Ω := by
    by_contra hEmp
    have _ : Subsingleton Ω := ⟨fun x ↦ False.elim (hEmp ⟨x⟩)⟩
    exact hNotCntΩ inferInstance
  obtain ⟨p₀⟩ := hΩ_ne
  have hp₀Max : p₀.1.asIdeal.IsMaximal := p₀.1.isPrime.isMaximal p₀.2
  let T₀ : Submodule R K := primeInvUnion K p₀.1.asIdeal
  let W : Submodule R K :=
    { carrier := { x : K | ∃ s : R, s ∉ p₀.1.asIdeal ∧
        algebraMap R K s * x ∈ Set.range (algebraMap R K) }
      zero_mem' := ⟨1, p₀.1.isPrime.one_notMem, 0, by simp⟩
      add_mem' := fun {x₁ x₂} ⟨s₁, hs₁, r₁, hr₁⟩ ⟨s₂, hs₂, r₂, hr₂⟩ ↦
        ⟨s₁ * s₂, p₀.1.isPrime.mul_notMem hs₁ hs₂, s₂ * r₁ + s₁ * r₂, by
          rw [map_add, map_mul, map_mul, map_mul, hr₁, hr₂]
          ring⟩
      smul_mem' := fun c {x} ⟨s, hs, r, hr⟩ ↦
        ⟨s, hs, c * r, by
          rw [Algebra.smul_def, map_mul, hr]
          ring⟩ }
  have hTp_le_W : ∀ p : Ω, p ≠ p₀ → primeInvUnion K p.1.asIdeal ≤ W := fun p hpne x ⟨m, hm⟩ ↦ by
    have hpMax : p.1.asIdeal.IsMaximal := p.1.isPrime.isMaximal p.2
    have hne_id : p₀.1.asIdeal ≠ p.1.asIdeal := fun heq ↦
      hpne (Subtype.ext (PrimeSpectrum.ext heq.symm))
    have hcop : IsCoprime p₀.1.asIdeal (p.1.asIdeal ^ m) :=
      (Ideal.isCoprime_iff_sup_eq.mpr (hp₀Max.coprime_of_ne hpMax hne_id)).pow_right
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have hv_not : v ∉ p₀.1.asIdeal := fun hv0 ↦
      p₀.1.isPrime.one_notMem (huv ▸ p₀.1.asIdeal.add_mem hu hv0)
    exact ⟨v, hv_not, hm v hv⟩
  have hInf : ∀ x : K, x ∈ T₀ → x ∈ W → x ∈ Set.range (algebraMap R K) :=
    fun x ⟨m, hm⟩ ⟨s, hs, r, hr⟩ ↦ by
      have hmax_sup : p₀.1.asIdeal ⊔ Ideal.span {s} = ⊤ := by
        by_contra hne
        have heq := (hp₀Max.eq_of_le hne le_sup_left).symm
        exact hs (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
      have hcop : IsCoprime (p₀.1.asIdeal ^ m) (Ideal.span {s}) :=
        (Ideal.isCoprime_iff_sup_eq.mpr hmax_sup).pow_left
      obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      obtain ⟨t, ht⟩ := hm u hu
      refine ⟨t + c * r, ?_⟩
      calc
        algebraMap R K (t + c * r)
            = algebraMap R K u * x + algebraMap R K c * (algebraMap R K s * x) := by
              rw [map_add, map_mul, ht, hr]
        _ = algebraMap R K (u + c * s) * x := by rw [map_add, map_mul]; ring
        _ = x := by rw [huv, map_one, one_mul]
  have hSup : T₀ ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hJ0 : Ideal.span {b} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hb0
    obtain ⟨Q, hQ_sup, hQ_fac⟩ := Ideal.eq_prime_pow_mul_coprime hJ0 p₀.1.asIdeal
    set e := Multiset.count p₀.1.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}))
    have hcop_e : IsCoprime (p₀.1.asIdeal ^ e) Q :=
      (Ideal.isCoprime_iff_sup_eq.mpr hQ_sup).pow_left
    obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop_e
    obtain ⟨p_elem, hp_elem, s, hsQ, hps1⟩ := Submodule.mem_sup.mp
      (hQ_sup.symm ▸ Submodule.mem_top : (1 : R) ∈ p₀.1.asIdeal ⊔ Q)
    have hs_not : s ∉ p₀.1.asIdeal := fun hs0 ↦
      p₀.1.isPrime.one_notMem (hps1 ▸ p₀.1.asIdeal.add_mem hp_elem hs0)
    have hbK_ne : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
    let z₁ : K := (algebraMap R K a / algebraMap R K b) * algebraMap R K v
    let z₂ : K := (algebraMap R K a / algebraMap R K b) * algebraMap R K u
    have hz₁ : z₁ ∈ T₀ := by
      refine ⟨e, fun y hy ↦ ?_⟩
      have hyv : y * v ∈ Ideal.span {b} := hQ_fac ▸ Ideal.mul_mem_mul hy hv
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hyv
      refine ⟨a * r, ?_⟩
      dsimp only [z₁]
      calc
        algebraMap R K (a * r)
            = algebraMap R K a * algebraMap R K r *
                (algebraMap R K b / algebraMap R K b) := by
              rw [div_self hbK_ne, mul_one, map_mul]
        _ = (algebraMap R K a / algebraMap R K b) *
              algebraMap R K (b * r) := by
              rw [map_mul]; ring
        _ = algebraMap R K y * ((algebraMap R K a / algebraMap R K b) *
              algebraMap R K v) := by
              rw [← hr, map_mul]; ring
    have hz₂ : z₂ ∈ W := by
      have hus : u * s ∈ Ideal.span {b} := hQ_fac ▸ Ideal.mul_mem_mul hu hsQ
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hus
      refine ⟨s, hs_not, a * t, ?_⟩
      dsimp only [z₂]
      calc
        algebraMap R K (a * t)
            = algebraMap R K a * algebraMap R K t *
                (algebraMap R K b / algebraMap R K b) := by
              rw [div_self hbK_ne, mul_one, map_mul]
        _ = (algebraMap R K a / algebraMap R K b) *
              algebraMap R K (b * t) := by
              rw [map_mul]; ring
        _ = algebraMap R K s * ((algebraMap R K a / algebraMap R K b) *
              algebraMap R K u) := by
              rw [← ht, map_mul]; ring
    refine Submodule.mem_sup.mpr ⟨z₁, hz₁, z₂, hz₂, ?_⟩
    dsimp only [z₁, z₂]
    rw [← mul_add, ← map_add, add_comm v u, huv, map_one, mul_one]
  let fMV : R →ₗ[R] T₀ × W :=
    { toFun := fun r ↦
        (⟨algebraMap R K r, 0, fun y _ ↦ ⟨y * r, map_mul _ y r⟩⟩,
         ⟨-algebraMap R K r, 1, p₀.1.isPrime.one_notMem, -r, by rw [map_neg, map_one, one_mul]⟩)
      map_add' := fun r₁ r₂ ↦ Prod.ext (Subtype.ext (map_add _ r₁ r₂))
        (Subtype.ext (by
          change -algebraMap R K (r₁ + r₂) = -algebraMap R K r₁ + -algebraMap R K r₂
          rw [map_add, neg_add]))
      map_smul' := fun c r ↦ Prod.ext
        (Subtype.ext (by
          change algebraMap R K (c * r) = c • algebraMap R K r
          rw [Algebra.smul_def, map_mul]))
        (Subtype.ext (by
          change -algebraMap R K (c * r) = c • -algebraMap R K r
          rw [Algebra.smul_def, map_mul, mul_neg])) }
  let gMV : (T₀ × W) →ₗ[R] K :=
    { toFun := fun z ↦ z.1.1 + z.2.1
      map_add' := fun z₁ z₂ ↦ by
        change (z₁.1.1 + z₂.1.1) + (z₁.2.1 + z₂.2.1) = (z₁.1.1 + z₁.2.1) + (z₂.1.1 + z₂.2.1)
        ring
      map_smul' := fun c z ↦ by
        change c • z.1.1 + c • z.2.1 = c • (z.1.1 + z.2.1)
        rw [smul_add] }
  have hfMV_inj : Function.Injective fMV := fun r₁ r₂ h ↦
    IsFractionRing.injective R K (congrArg (fun z : T₀ × W ↦ z.1.1) h)
  have hgMV_surj : Function.Surjective gMV := fun z ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hSup.symm ▸ Submodule.mem_top : z ∈ T₀ ⊔ W)
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hexactMV : Function.Exact fMV gMV := fun ⟨x, y⟩ ↦ by
    constructor
    · intro hxy0
      have hx_eq : x.1 = -y.1 := eq_neg_of_add_eq_zero_left hxy0
      have hxW : x.1 ∈ W := hx_eq ▸ neg_mem y.2
      obtain ⟨r, hr⟩ := hInf x.1 x.2 hxW
      refine ⟨r, Prod.ext (Subtype.ext hr) (Subtype.ext ?_)⟩
      change -algebraMap R K r = y.1
      rw [hr, hx_eq, neg_neg]
    · rintro ⟨r, hxy⟩
      rw [← hxy]
      exact add_neg_cancel (algebraMap R K r)
  let B := eventualIntegerSubmodule R K
  let SMV : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom fMV) (ModuleCat.ofHom gMV)
      (ModuleCat.hom_ext (LinearMap.ext fun r ↦ add_neg_cancel (algebraMap R K r)))
  have hSMV : SMV.ShortExact :=
    ModuleCat.shortComplex_shortExact SMV hexactMV hfMV_inj hgMV_surj
  let oneB : B := ⟨fun _ ↦ 1, (mem_eventualIntegerSubmodule_iff _).mpr
    (by
      have hemp : { n : ℕ | (1 : K) ∉ Set.range (algebraMap R K) } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h ⟨1, map_one _⟩
      rw [hemp]
      exact Set.finite_empty)⟩
  let φR : R →ₗ[R] B := LinearMap.toSpanSingleton R B oneB
  have hδ0 : hSMV.extClass.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom φR)) (add_comm 1 0) = 0 :=
    hSub.elim _ 0
  obtain ⟨yψ, hyψ⟩ :=
    Abelian.Ext.contravariant_sequence_exact₁ hSMV (ModuleCat.of R B)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom φR)) (add_comm 1 0) hδ0
  let ψ : (T₀ × W) →ₗ[R] B := (Abelian.Ext.homEquiv₀ yψ).hom
  have hψ_comp : ψ.comp fMV = φR := by
    have hy' : (Abelian.Ext.mk₀ SMV.f).comp yψ (zero_add 0) =
        Abelian.Ext.mk₀ (ModuleCat.ofHom φR) := hyψ
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply yψ, Abelian.Ext.mk₀_comp_mk₀] at hy'
    exact congrArg ModuleCat.Hom.hom ((Abelian.Ext.mk₀_bijective _ _).1 hy')
  let f₀ : T₀ →ₗ[R] B := ψ.comp (LinearMap.inl R T₀ W)
  let gW : W →ₗ[R] B := ψ.comp (LinearMap.inr R T₀ W)
  let oneT₀ : T₀ := ⟨1, 0, fun y _ ↦ ⟨y, (mul_one _).symm⟩⟩
  let oneW : W := ⟨1, 1, p₀.1.isPrime.one_notMem, 1, by rw [map_one, one_mul]⟩
  let b₀ : B := f₀ oneT₀
  let b : B := gW oneW
  have hb_diff : b₀ - b = oneB := by
    have h1 := LinearMap.congr_fun hψ_comp 1
    have hf1 : fMV 1 = (oneT₀, -oneW) := by
      refine Prod.ext (Subtype.ext (map_one _)) (Subtype.ext ?_)
      change -algebraMap R K 1 = -(1 : K)
      rw [map_one]
    have hφ1 : φR 1 = oneB := one_smul R oneB
    rw [LinearMap.comp_apply, hf1, hφ1] at h1
    have hsplit : (oneT₀, -oneW) = LinearMap.inl R T₀ W oneT₀ - LinearMap.inr R T₀ W oneW :=
      Prod.ext (sub_zero oneT₀).symm (zero_sub oneW).symm
    rw [hsplit, map_sub] at h1
    exact h1
  let Ω' := { p : Ω // p ≠ p₀ }
  have hNotCntΩ' : ¬ Countable Ω' := fun hcΩ' ↦ by
    apply hNotCntΩ
    have hset : ({ p : Ω | p ≠ p₀ }).Countable := Set.countable_coe_iff.mpr hcΩ'
    have huniv : (Set.univ : Set Ω).Countable := by
      have heq : (Set.univ : Set Ω) = {p₀} ∪ { p : Ω | p ≠ p₀ } := by
        ext p; simp [em]
      rw [heq]
      exact (Set.countable_singleton p₀).union hset
    exact Set.countable_univ_iff.mp huniv
  have hb_ev : ∀ p : Ω', ∃ N : ℕ, ∀ n ≥ N, b.1 n ∈ algebraMap R K '' (p.1.1.asIdeal : Set R) :=
    fun p ↦ by
      let hpW : primeInvUnion K p.1.1.asIdeal →ₗ[R] B :=
        gW.comp (Submodule.inclusion (hTp_le_W p.1 p.2))
      exact eventual_mem_prime_of_extension p.1.1 p.1.2 b hpW rfl
  choose Np hNp using hb_ev
  have hex_inf : ∃ N : ℕ, ({ p : Ω' | Np p = N }).Infinite := by
    by_contra! hall_fin
    apply hNotCntΩ'
    have huniv : (Set.univ : Set Ω') = ⋃ N : ℕ, { p : Ω' | Np p = N } := by
      ext p; simp
    exact Set.countable_univ_iff.mp
      (huniv ▸ Set.countable_iUnion fun N ↦ (hall_fin N).countable)
  obtain ⟨N₁, hN₁_inf⟩ := hex_inf
  have hfin_b : { n : ℕ | b.1 n ∉ Set.range (algebraMap R K) }.Finite :=
    (mem_eventualIntegerSubmodule_iff b.1).mp b.2
  let N₂ : ℕ := hfin_b.toFinset.sup id + 1
  have hb_zero_ev : ∀ n ≥ max N₁ N₂, b.1 n = 0 := fun n hn ↦ by
    have hn₂ : n ∉ hfin_b.toFinset := fun hmem ↦ by
      have hle : n ≤ hfin_b.toFinset.sup id := Finset.le_sup (f := id) hmem
      have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
      omega
    have hbn_R : b.1 n ∈ Set.range (algebraMap R K) := by
      by_contra hnb
      exact hn₂ (hfin_b.mem_toFinset.mpr hnb)
    obtain ⟨r, hr⟩ := hbn_R
    by_cases hr0 : r = 0
    · rw [← hr, hr0, map_zero]
    · have hJ0 : Ideal.span {r} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hr0
      let M := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})
      let toIdeal : Ω' → Ideal R := fun p ↦ p.1.1.asIdeal
      have hinj_id : Function.Injective toIdeal := fun _ _ h ↦
        Subtype.ext (Subtype.ext (PrimeSpectrum.ext h))
      have himg_inf : (toIdeal '' { p : Ω' | Np p = N₁ }).Infinite :=
        hN₁_inf.image hinj_id.injOn
      have himg_sub : toIdeal '' { p : Ω' | Np p = N₁ } ⊆ { q : Ideal R | q ∈ M } := by
        rintro _ ⟨p, hpN, rfl⟩
        have hnN₁ : Np p ≤ n := hpN.symm ▸ (le_max_left N₁ N₂).trans hn
        obtain ⟨r', hr'p, hr'eq⟩ := hNp p n hnN₁
        have hrr' : r = r' := IsFractionRing.injective R K (hr.trans hr'eq.symm)
        exact (Ideal.mem_normalizedFactors_iff hJ0).mpr
          ⟨p.1.1.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hrr' ▸ hr'p))⟩
      exact absurd ((Multiset.finite_toSet M).subset himg_sub) himg_inf
  let h₀ : T₀ →ₗ[R] B :=
    { toFun := fun x ↦
        ⟨fun n ↦ x.1 * b.1 n, (mem_eventualIntegerSubmodule_iff _).mpr
          ((Set.finite_Iio (max N₁ N₂)).subset fun n hn ↦ by
            by_contra hge
            have hb0 := hb_zero_ev n (le_of_not_gt hge)
            exact hn ⟨0, by rw [hb0, mul_zero, map_zero]⟩)⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (funext fun n ↦ add_mul x₁.1 x₂.1 (b.1 n))
      map_smul' := fun c x ↦ Subtype.ext (funext fun n ↦ by
        change (c • x).1 * b.1 n = c • (x.1 * b.1 n)
        rw [Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, mul_assoc]) }
  have hh₀_one : h₀ oneT₀ = b := Subtype.ext (funext fun n ↦ one_mul (b.1 n))
  have hdiff_one : (f₀ - h₀) oneT₀ = oneB := by
    rw [LinearMap.sub_apply, hh₀_one, hb_diff]
  obtain ⟨N₃, hN₃⟩ := eventual_mem_prime_of_extension p₀.1 p₀.2 oneB (f₀ - h₀) hdiff_one
  obtain ⟨r, hrp₀, hr1⟩ := hN₃ N₃ le_rfl
  have hr_eq1 : r = 1 :=
    IsFractionRing.injective R K (hr1.trans (map_one (algebraMap R K)).symm)
  exact p₀.1.isPrime.one_notMem (hr_eq1 ▸ hrp₀)

/-- **Proposition 3.6, consequence** (`\label{prop:uncountable-spectrum}`,
`inverse_limits_note.tex:L424-428` and `L481-484`): over a Dedekind domain `R` with uncountable
prime spectrum and fraction field `K`, `B = eventualIntegerSubmodule R K` belongs to `𝓛_R ⊆ 𝓒_R`
but is not cotorsion; hence `Cot(R) ⊂ 𝓒_R` strictly. -/
theorem exists_mem_classC_and_not_isCotorsion_of_uncountable_primeSpectrum {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hUncnt : ¬ #(PrimeSpectrum R) ≤ ℵ₀) :
    IsCountableSurjectiveInjectiveLimit R (eventualIntegerSubmodule R K) ∧
      IsSummandOfCountableSurjectiveInjectiveLimit R (eventualIntegerSubmodule R K) ∧
      ¬ Module.IsCotorsion R (eventualIntegerSubmodule R K) := by
  have hL : IsCountableSurjectiveInjectiveLimit R (eventualIntegerSubmodule R K) :=
    eventualIntegerSubmodule_mem_classL
  refine ⟨hL, hL.isSummandOfCountableSurjectiveInjectiveLimit, fun hCot ↦ ?_⟩
  exact not_subsingleton_ext_one_fractionRing_eventualIntegerSubmodule (K := K) hUncnt
    ((isCotorsion_iff_ext_one_fractionRing_subsingleton (K := K)).mp hCot)

end Proposition36

/-! ### Proposition 3.7: The Dedekind Domain Criterion -/

section Proposition37

/-- **Proposition 3.7** (`\label{prop:dedekind-criterion}`, `inverse_limits_note.tex:L486-497`):
for a Dedekind domain `R` with fraction field `K`, the following are equivalent:
1. `𝓒_R = Cot(R)` (`∀ M, IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M`)
2. `#(PrimeSpectrum R) ≤ ℵ₀`
3. `K` is at most countably generated as an `R`-module. -/
theorem dedekind_classC_eq_cotorsion_tfae {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    List.TFAE
      [∀ (M : Type u) [AddCommGroup M] [Module R M],
          IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M,
       #(PrimeSpectrum R) ≤ ℵ₀,
       ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤] := by
  classical
  tfae_have 1 → 2 := by
    intro hEq
    by_contra hUncnt
    obtain ⟨_, hBC, hBnotCot⟩ :=
      exists_mem_classC_and_not_isCotorsion_of_uncountable_primeSpectrum (K := K) hUncnt
    exact hBnotCot ((hEq (eventualIntegerSubmodule R K)).mp hBC)
  tfae_have 2 → 3 := (card_primeSpectrum_le_aleph0_iff_countable_span_fractionRing (K := K)).mp
  tfae_have 3 → 1 := by
    rintro ⟨S, hS_cnt, hS_top⟩ M _ _
    refine ⟨fun hMC ↦ ?_, isCotorsion_subset_classC_of_isDedekindDomain⟩
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty.mp hEmp, Submodule.span_empty] at hS_top
      have h10 : (1 : K) ∈ (⊥ : Submodule R K) := hS_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h10
      exact one_ne_zero h10
    obtain ⟨g, rfl⟩ := hS_cnt.exists_eq_range hS_ne
    let P_sub : ℕ → Submodule R K :=
      fun n ↦ Submodule.span R ((Finset.range (n + 1)).image g : Set K)
    have hMono : Monotone P_sub := fun i j hij ↦
      Submodule.span_mono (by
        intro x hx
        rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨k, hk, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g
          (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega)))))
    have hTop : ⨆ n : ℕ, P_sub n = ⊤ := by
      rw [eq_top_iff, ← hS_top, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem k (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem g
          (Finset.mem_range.mpr (Nat.lt_succ_self k)))))
    have _ : Module.IsTorsionFree R K :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective R K)
    have hProj : ∀ n : ℕ, Module.Projective R (P_sub n) := fun n ↦ by
      have hFG : (P_sub n).FG := Submodule.fg_span (Finset.finite_toSet _)
      have _ : Module.Finite R (P_sub n) := Module.Finite.iff_fg.mpr hFG
      have _ : Module.FinitePresentation R (P_sub n) :=
        Module.finitePresentation_of_finite R (P_sub n)
      have _ : Module.IsTorsionFree R (P_sub n) := by
        rw [Module.isTorsionFree_iff_smul_eq_zero]
        intro r x hrx
        have hrxK : r • x.1 = 0 := congrArg Subtype.val hrx
        exact (Module.isTorsionFree_iff_smul_eq_zero.mp ‹Module.IsTorsionFree R K› r x.1 hrxK).imp
          id fun hx0 ↦ Subtype.ext hx0
      exact projective_of_flat_of_finitePresentation
    have hExtM : Subsingleton (Abelian.Ext.{u} (ModuleCat.of R K) (ModuleCat.of R M) 1) :=
      ext_one_subsingleton_of_countable_projective_iSup_mem_classC P_sub hMono hTop hProj hMC
    exact (isCotorsion_iff_ext_one_fractionRing_subsingleton (K := K)).mpr hExtM
  tfae_finish

/-- **Proposition 3.7 (spectrum form)** (`\label{prop:dedekind-criterion}`,
`inverse_limits_note.tex:L486-495`): for a Dedekind domain `R`, `𝓒_R = Cot(R)` if and only if
`#(PrimeSpectrum R) ≤ ℵ₀`. -/
theorem dedekind_classC_eq_cotorsion_iff_card_primeSpectrum_le_aleph0 {R : Type u}
    [CommRing R] [IsDedekindDomain R] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
        IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M) ↔
      #(PrimeSpectrum R) ≤ ℵ₀ :=
  (dedekind_classC_eq_cotorsion_tfae (R := R) (K := FractionRing R)).out 1 2

/-- **Proposition 3.7 (fraction-field generation form)** (`\label{prop:dedekind-criterion}`,
`inverse_limits_note.tex:L486-495`): for a Dedekind domain `R` with fraction field `K`,
`𝓒_R = Cot(R)` if and only if `K` is at most countably generated over `R`. -/
theorem dedekind_classC_eq_cotorsion_iff_countable_span_fractionRing {R K : Type u}
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M],
        IsSummandOfCountableSurjectiveInjectiveLimit R M ↔ Module.IsCotorsion R M) ↔
      ∃ S : Set K, S.Countable ∧ Submodule.span R S = ⊤ :=
  (dedekind_classC_eq_cotorsion_tfae (R := R) (K := K)).out 1 3

end Proposition37

end Papers.arxiv_2609_36089

end
