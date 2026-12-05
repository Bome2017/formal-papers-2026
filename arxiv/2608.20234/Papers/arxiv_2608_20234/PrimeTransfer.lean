module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.Algorithms
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Action.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# General Prime First-Passage Kernel, Digit Lemmas, and Localization

Formalization of the first half of Section 4 (`\label{sec:transfer}`, L888–1059) of
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel) for an arbitrary prime modulus `p` and finite alphabet `I`:
the residue fairness rule, the general prime first-passage kernel `κ`, the rank-to-kernel
identity, section operators, carry and certificate kernels and their linear identities, the digit
and rotation lemmas, and the upper/lower/head/contraction localization lemmas.

## Main declarations

- `residueOutcome`, `residueOutcome_def`, `lem_residue`, `measurable_residueOutcome`:
  residue fairness rule (`lem:residue`).
- `colVec`, `colVec_def`, `colVec_apply`, `colVec_zero`, `colVec_le_iff`, `colVec_injective`,
  `monWeight_colVec`: digit column vectors in `I →₀ ℕ`.
- `primePathCount`, `primeKernel`, `primeKernel_zero_left`, `eq_rank_kernel_prime`:
  first-passage kernel (`def:kernel`) and rank formula (`eq:rank-kernel`).
- `primeSectionOp`, `carryKernel`, `certH`, `certC`, `certUniv`, `lem_kernel_identities`:
  section operators, carry/certificate kernels, and kernel identities (`lem:kernel-identities`).
- `lem_digit`, `lem_crossing`, `rotationAddAction`, `lem_rotation`:
  digit membership, crossing divisibility, and cyclic rotation divisibility.
- `lem_upper`, `lem_lower`, `lem_head`, `lem_contraction`:
  upper/lower localization, pure-head lemma, and scale contraction bijection.

## Source correspondence

Read against `manuscript_arxiv_v2.tex` (`arXiv:2608.20234v2`):
- `\label{def:kernel}` (L904–911): `primePathCount`, `primeKernel`.
- `\label{lem:residue}` (L923–926): `residueOutcome`, `lem_residue`, `measurable_residueOutcome`.
- `\label{eq:rank-kernel}` (L935–938): `eq_rank_kernel_prime`.
- `\label{lem:kernel-identities}` (L943–960): `primeSectionOp`, `carryKernel`, `certH`, `certC`,
  `certUniv`, `lem_kernel_identities`.
- `\label{lem:digit}`, `\label{lem:rotation}` (L986–1015):
  `lem_digit`, `lem_crossing`, `rotationAddAction`, `lem_rotation`.
- `\label{lem:upper}`, `\label{lem:contraction}`
  (L1021–1059): `lem_upper`, `lem_lower`, `lem_head`, `lem_contraction`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

/-! ### Residue fairness rule (`lem:residue`) -/

section ResidueRule

/-- Residue outcome `J = (r mod m)` in `Fin m` at stopping time `hittingTime (Hm I m)`
(`lem:residue`). -/
noncomputable def residueOutcome {I : Type*} [LinearOrder I] (m : ℕ) (hm : 1 ≤ m)
    (ω : ℕ → I) : Fin m := by
  classical exact if htop : hittingTime (Hm I m) ω = ⊤ then ⟨0, hm⟩ else ⟨avoidingRank (Hm I m)
    (prefixWord ((hittingTime (Hm I m) ω).untop htop) ω) % m, Nat.mod_lt _ hm⟩

/-- Definitional unfolding of `residueOutcome`. -/
lemma residueOutcome_def {I : Type*} [LinearOrder I] (m : ℕ) (hm : 1 ≤ m) (ω : ℕ → I) :
    (residueOutcome m hm ω).1 = if htop : hittingTime (Hm I m) ω = ⊤ then 0 else avoidingRank
      (Hm I m) (prefixWord ((hittingTime (Hm I m) ω).untop htop) ω) % m := by
  classical
  rw [residueOutcome]; split_ifs <;> rfl

private lemma isAvoidingPath_take_not_mem {I : Type*} {E : Set (I →₀ ℕ)} {x : I →₀ ℕ} {w : List I}
    (hw : IsAvoidingPath E x w) {k : ℕ} (hk : k < w.length) : wordCounts (w.take k) ∉ E :=
  fun hkE ↦ ((isAvoidingPath_def E x w).mp hw).2 k hk ⟨hkE, fun hxeq ↦ by
    have hwt := congrArg monWeight hxeq; rw [monWeight_wordCounts, List.length_take_of_le hk.le,
      ← ((isAvoidingPath_def E x w).mp hw).1, monWeight_wordCounts] at hwt; omega⟩

private lemma hittingTime_eq_of_cyl_avoiding' {I : Type*} {E : Set (I →₀ ℕ)} {x : I →₀ ℕ}
    (hx : x ∈ E) {w : List I} (hw : IsAvoidingPath E x w) (hw_ne : w ≠ []) {ω : ℕ → I}
    (hω : ω ∈ wordCylinder w) : hittingTime E ω = (w.length : WithTop ℕ) := by
  rw [hittingTime_eq_coe_iff E ω (List.length_pos_iff.mpr hw_ne)]
  have hpfx : prefixWord w.length ω = w := (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω
  refine ⟨by rwa [← wordCounts_prefixWord, hpfx, ((isAvoidingPath_def E x w).mp hw).1],
    fun k _ hkl hkE ↦ ?_⟩
  rw [← wordCounts_prefixWord, ← (List.ext_getElem (by simp [hkl.le]) fun _ _ _ ↦ by
    simp [prefixWord_def] : (prefixWord w.length ω).take k = prefixWord k ω), hpfx] at hkE
  exact isAvoidingPath_take_not_mem hw hkl hkE

private def modResidueEquiv (m q : ℕ) (hm : 0 < m) (j : Fin m) :
    {r : Fin (q * m) // r.1 % m = j.1} ≃ Fin q where
  toFun r := ⟨r.1.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq r.1.isLt (Nat.mul_comm q m))⟩
  invFun k := ⟨⟨k.1 * m + j.1, by nlinarith [k.isLt, j.isLt]⟩, by
    dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
  left_inv r := by ext; dsimp only; have := Nat.div_add_mod r.1.1 m; rw [r.2] at this; nlinarith
  right_inv k := by
    ext; dsimp only; rw [mul_comm k.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Residue fairness rule (`lem:residue`): for every `m ≥ 1`, `residueOutcome m hm` is
`ℱ_T`-measurable (every fiber is `ℱ_T`-measurable) and satisfies `P_π(J = j) = 1 / m` for every
non-degenerate `π`. -/
theorem lem_residue {I : Type*} [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [LinearOrder I] {m : ℕ} (hm : 1 ≤ m) :
    (∀ j : Fin m,
      MeasurableSet[(isStoppingTime_hittingTime (I := I) (Hm I m)).measurableSpace]
        {ω | residueOutcome m hm ω = j}) ∧
    (∀ π : PMF I, IsNonDegenerate π → ∀ j : Fin m,
      sourceMeasure π {ω | residueOutcome m hm ω = j} = (m : ℝ≥0∞)⁻¹) := by
  classical
  have hτ := isStoppingTime_hittingTime (I := I) (Hm I m)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hu : ∀ j : Fin 1, {ω : ℕ → I | residueOutcome 1 hm ω = j} = Set.univ :=
      fun _ ↦ Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
    exact ⟨fun j ↦ hu j ▸ ⟨MeasurableSet.univ, fun n ↦ (Set.univ_inter _).symm ▸ hτ n⟩,
      fun _ _ j ↦ by simp [hu j]⟩
  have hm_pos : 0 < m := by omega
  let q : (I →₀ ℕ) → ℕ := fun x ↦ avoidingCount (Hm I m) x / m
  have hq_mul : ∀ x ∈ Hm I m, q x * m = avoidingCount (Hm I m) x := fun x hx ↦
    Nat.div_mul_cancel (((avoidingCount_modEq_multinomialCoeff_of_dvd (Hm I m) m
      (fun y hy ↦ (mem_Hm I m y).mp hy) x).dvd_iff dvd_rfl).mpr ((mem_Hm I m x).mp hx))
  let B : Fin m → Set (List I) := fun j ↦
    {w | ∃ x ∈ Hm I m, IsAvoidingPath (Hm I m) x w ∧ avoidingRank (Hm I m) w % m = j.1}
  let A : Fin m → Set (ℕ → I) := fun j ↦
    (if j.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) ∪ ⋃ w : B j, wordCylinder w.1
  have hw_ne : ∀ x ∈ Hm I m, ∀ w, IsAvoidingPath (Hm I m) x w → w ≠ [] := by
    rintro x hx _ hw rfl
    rw [show x = 0 by simpa using ((isAvoidingPath_def (Hm I m) x []).mp hw).1.symm,
      mem_Hm, multinomialCoeff_zero] at hx; exact absurd (Nat.le_of_dvd Nat.one_pos hx) (by omega)
  have hA_eq : ∀ j : Fin m, {ω | residueOutcome m hm ω = j} = A j := fun j ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, A, Set.mem_union, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_cases htop : hittingTime (Hm I m) ω = ⊤
      · exact Or.inl (by simp [show j.1 = 0 by rw [← hj, residueOutcome_def]; simp [htop], htop])
      · set t := (hittingTime (Hm I m) ω).untop htop
        have ht1 : 1 ≤ t :=
          WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime (Hm I m) ω)
        obtain ⟨hx, hw⟩ := avoidingPath_of_hittingTime_coe hm2 (WithTop.coe_untop _ htop).symm ht1
        refine Or.inr ⟨prefixWord t ω, ⟨walkState t ω, hx, hw, ?_⟩,
          (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl⟩
        rw [← hj, residueOutcome_def]; simp only [htop, ↓reduceDIte]; rfl
    · rintro (htop | ⟨w, ⟨x, hx, hwP, hmod⟩, hcyl⟩)
      · split_ifs at htop with hj0 <;>
          [exact Fin.ext (by simp [residueOutcome_def, Set.mem_ofPred_eq.mp htop, hj0]);
           exact False.elim htop]
      · have hte := hittingTime_eq_of_cyl_avoiding' hx hwP (hw_ne x hx w hwP) hcyl
        have htop : hittingTime (Hm I m) ω ≠ ⊤ := hte ▸ WithTop.coe_ne_top
        have htu : (hittingTime (Hm I m) ω).untop htop = w.length :=
          WithTop.coe_inj.mp ((WithTop.coe_untop _ htop).trans hte)
        exact Fin.ext (by simp [residueOutcome_def, htop, htu,
          (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hcyl, hmod])
  have hdisj_cyl : ∀ {w₁ w₂}, w₁ ∈ (⋃ j, B j) → w₂ ∈ (⋃ j, B j) → w₁ ≠ w₂ →
      Disjoint (wordCylinder w₁) (wordCylinder w₂) := fun hw₁ hw₂ hne_w ↦
    Set.disjoint_left.mpr fun ω hω₁ hω₂ ↦ by
      rcases Set.mem_iUnion.mp hw₁ with ⟨_, x₁, hx₁, hP₁, _⟩
      rcases Set.mem_iUnion.mp hw₂ with ⟨_, x₂, hx₂, hP₂, _⟩
      have hlen : _ = _ := WithTop.coe_inj.mp
        ((hittingTime_eq_of_cyl_avoiding' hx₁ hP₁ (hw_ne x₁ hx₁ _ hP₁) hω₁).symm.trans
         (hittingTime_eq_of_cyl_avoiding' hx₂ hP₂ (hw_ne x₂ hx₂ _ hP₂) hω₂))
      exact hne_w (((mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hω₁).symm.trans
        ((mem_wordCylinder_iff_prefixWord_eq hlen.symm ω).mp hω₂))
  have hleSup : ∀ n : ℕ, drawFiltration I n ≤ ⨆ t, drawFiltration I t := fun n ↦
    le_iSup (fun t : ℕ ↦ (drawFiltration I t : MeasurableSpace (ℕ → I))) n
  have hmeas_A_sup : ∀ j : Fin m, MeasurableSet[⨆ t, drawFiltration I t] (A j) := fun j ↦ by
    refine MeasurableSet.union (m := ⨆ t, drawFiltration I t) ?_ (MeasurableSet.iUnion
      (m := ⨆ t, drawFiltration I t) fun w ↦
        hleSup w.1.length _ (measurableSet_wordCylinder_drawFiltration le_rfl))
    split_ifs
    · rw [show {ω : ℕ → I | hittingTime (Hm I m) ω = ⊤} =
          (⋃ n : ℕ, {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})ᶜ from by
        ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        exact ⟨fun ht n hle ↦ not_le_of_gt (WithTop.coe_lt_top n) (ht ▸ hle),
          fun hnot ↦ by_contra fun hne ↦ hnot _ (WithTop.coe_untop _ hne).symm.le⟩]
      exact (MeasurableSet.iUnion (m := ⨆ t, drawFiltration I t) fun n ↦ hleSup n _ (hτ n)).compl
    · exact @MeasurableSet.empty _ (⨆ t, drawFiltration I t)
  refine ⟨fun j ↦ ?_, fun π hπ j ↦ ?_⟩
  · rw [hA_eq j]; refine ⟨hmeas_A_sup j, fun n ↦ ?_⟩
    change MeasurableSet[drawFiltration I n] (A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)})
    rw [show A j ∩ {ω | hittingTime (Hm I m) ω ≤ (n : WithTop ℕ)} =
        ⋃ w : {w : B j // w.1.length ≤ n}, wordCylinder w.1.1 from by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
        Subtype.exists]
      refine ⟨?_, fun ⟨w, ⟨x, hx, hwP, hmod⟩, hl, hc⟩ ↦ ⟨Or.inr ⟨w, ⟨x, hx, hwP, hmod⟩, hc⟩, by
        rw [hittingTime_eq_of_cyl_avoiding' hx hwP (hw_ne x hx w hwP) hc]
        exact WithTop.coe_le_coe.mpr hl⟩⟩
      rintro ⟨htop | ⟨w, ⟨x, hx, hwP, hmod⟩, hc⟩, hle⟩
      · split_ifs at htop <;> [exact absurd (WithTop.coe_lt_top n) (not_lt_of_ge (htop ▸ hle));
          exact False.elim htop]
      · rw [hittingTime_eq_of_cyl_avoiding' hx hwP (hw_ne x hx w hwP) hc] at hle
        exact ⟨w, ⟨x, hx, hwP, hmod⟩, WithTop.coe_le_coe.mp hle, hc⟩]
    exact MeasurableSet.iUnion fun w ↦ measurableSet_wordCylinder_drawFiltration w.2
  · rw [hA_eq j]; let C : ℝ≥0∞ := ∑' x : Hm I m, (q x.1 : ℝ≥0∞) * pmfMonomial π x.1
    have hA_eq_C : ∀ j' : Fin m, sourceMeasure π (A j') = C := fun j' ↦ by
      have htz : sourceMeasure π {ω | hittingTime (Hm I m) ω = ⊤} = 0 := by
        simpa using ae_iff.mp (hittingTime_Hm_ae_ne_top hm hπ)
      have hdrop : sourceMeasure π (A j') = sourceMeasure π (⋃ w : B j', wordCylinder w.1) :=
        le_antisymm ((measure_union_le _ _).trans_eq (by
          rw [show sourceMeasure π (if j'.1 = 0 then {ω | hittingTime (Hm I m) ω = ⊤} else ∅) = 0
            from by split_ifs <;> simp [htz], zero_add])) (measure_mono Set.subset_union_right)
      rw [hdrop, measure_iUnion (f := fun w : B j' ↦ wordCylinder w.1)
        (fun w₁ w₂ hne ↦ hdisj_cyl (Set.mem_iUnion.mpr ⟨j', w₁.2⟩) (Set.mem_iUnion.mpr ⟨j', w₂.2⟩)
          (mt Subtype.ext hne)) (fun w ↦ measurableSet_wordCylinder w.1)]
      simp_rw [sourceMeasure_wordCylinder]
      let Bfib (x : Hm I m) :=
        {w : {w : List I // IsAvoidingPath (Hm I m) x.1 w} // avoidingRank (Hm I m) w.1 % m = j'.1}
      let heq_sig : B j' ≃ Σ x : Hm I m, Bfib x :=
        { toFun := fun ⟨w, hmem⟩ ↦
            ⟨⟨wordCounts w, by
                obtain ⟨x, hx, hw, _⟩ := hmem; exact ((isAvoidingPath_def _ x w).mp hw).1 ▸ hx⟩,
             ⟨⟨w, by
                obtain ⟨x, _, hw, _⟩ := hmem; exact ((isAvoidingPath_def _ x w).mp hw).1 ▸ hw⟩,
              by obtain ⟨_, _, _, hmod⟩ := hmem; exact hmod⟩⟩
          invFun := fun ⟨⟨x, hx⟩, ⟨⟨w, hw⟩, hmod⟩⟩ ↦ ⟨w, x, hx, hw, hmod⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨x, _⟩, ⟨⟨w, hw⟩, _⟩⟩ ↦ by
            obtain rfl : wordCounts w = x := ((isAvoidingPath_def (Hm I m) x w).mp hw).1; rfl }
      rw [← heq_sig.symm.tsum_eq (fun i : B j' ↦ pmfMonomial π (wordCounts i.1)), tsum_sigma']
      refine tsum_congr fun x ↦ ?_
      simp_rw [show ∀ w : Bfib x, pmfMonomial π (wordCounts (heq_sig.symm ⟨x, w⟩).1) =
        pmfMonomial π x.1 from fun ⟨⟨w, hw⟩, _⟩ ↦
          congrArg (pmfMonomial π) ((isAvoidingPath_def (Hm I m) x.1 w).mp hw).1]
      have heq_fin : Bfib x ≃ Fin (q x.1) :=
        ((Equiv.subtypeEquiv (avoidingOrderIso (Hm I m) x.1).toEquiv fun ⟨w, hw⟩ ↦ by
          simp [avoidingOrderIso_apply]).trans (Equiv.subtypeEquiv
            (Fin.castOrderIso (hq_mul x.1 x.2).symm).toEquiv (fun _ ↦ Iff.rfl))).trans
          (modResidueEquiv m (q x.1) hm_pos j')
      rw [heq_fin.tsum_eq (fun _ : Fin (q x.1) ↦ pmfMonomial π x.1),
        tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hdisj_A : Pairwise (Function.onFun Disjoint A) := fun j₁ j₂ hij ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hij ((by rw [← hA_eq j₁] at h₁; exact h₁ :
        residueOutcome m hm ω = j₁).symm.trans (by rw [← hA_eq j₂] at h₂; exact h₂))
    have htot : (m : ℝ≥0∞) * C = 1 := calc
      (m : ℝ≥0∞) * C = ∑' j' : Fin m, sourceMeasure π (A j') := by
        simp [tsum_fintype, hA_eq_C, nsmul_eq_mul]
      _ = sourceMeasure π (⋃ j' : Fin m, A j') := (measure_iUnion hdisj_A fun j' ↦
          (iSup_le fun t ↦ (drawFiltration I).le t) _ (hmeas_A_sup j')).symm
      _ = 1 := by rw [Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨residueOutcome m hm ω,
          (hA_eq _).subset rfl⟩, measure_univ]
    rw [hA_eq_C j]; exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- Measurability of `residueOutcome m hm` with respect to the stopping-time `σ`-algebra
`ℱ_T`. -/
lemma measurable_residueOutcome {I : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [LinearOrder I] {m : ℕ} (hm : 1 ≤ m) [MeasurableSpace (Fin m)] :
    Measurable[(isStoppingTime_hittingTime (I := I) (Hm I m)).measurableSpace]
      (residueOutcome m hm) := fun s _ ↦ by
  rw [show residueOutcome m hm ⁻¹' s = ⋃ j ∈ s, {ω : ℕ → I | residueOutcome m hm ω = j}
    by ext ω; simp]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun j _ ↦ (lem_residue hm).1 j

end ResidueRule

/-! ### Digit columns, general prime first-passage kernel (`def:kernel`), and rank formula -/

section DigitColumnsAndKernel

/-- Digit column vector `a : I → Fin p` embedded into `I →₀ ℕ`. -/
noncomputable def colVec {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)
/-- Definitional unfolding of `colVec`. -/
lemma colVec_def {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) :
    colVec a = Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ) := by rfl
/-- Coordinate evaluation of `colVec a`. -/
@[simp, grind =] lemma colVec_apply {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) (i : I) :
    colVec a i = (a i : ℕ) := by simp [colVec_def]
/-- `colVec 0 = 0`. -/
@[simp] lemma colVec_zero {p : ℕ} [NeZero p] {I : Type*} [Fintype I] :
    colVec (0 : I → Fin p) = 0 := by ext i; simp
/-- Every coordinate of `colVec a` is strictly less than `p`. -/
lemma colVec_apply_lt {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) (i : I) :
    colVec a i < p := by rw [colVec_apply]; exact (a i).isLt
/-- Order equivalence `colVec a ≤ colVec b ↔ a ≤ b`. -/
lemma colVec_le_iff {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p) :
    colVec a ≤ colVec b ↔ a ≤ b :=
  ⟨fun h i ↦ Fin.le_def.mpr (by simpa using h i),
   fun h i ↦ by simpa using Fin.le_def.mp (h i)⟩
/-- Injectivity of `colVec`. -/
lemma colVec_injective {p : ℕ} {I : Type*} [Fintype I] :
    Function.Injective (colVec (p := p) (I := I)) := fun a b h ↦ funext fun i ↦
  Fin.ext (by simpa using congrArg (fun f : I →₀ ℕ ↦ f i) h)
/-- Weight of `colVec a` is `∑ i : I, (a i : ℕ)`. -/
@[simp, grind =] lemma monWeight_colVec {p : ℕ} {I : Type*} [Fintype I] (a : I → Fin p) :
    monWeight (colVec a) = ∑ i : I, (a i : ℕ) := by
  rw [monWeight_def, colVec_def, Finsupp.equivFunOnFinite_symm_sum]

/-- Number `φ(v, z)` of monotone paths from `v` to `z` avoiding `H_p \ {z}` when `z ∈ H_p`
(and `0` when `z ∉ H_p` or `¬ v ≤ z`). -/
noncomputable def primePathCount (p : ℕ) {I : Type*} (v z : I →₀ ℕ) : ℕ := by
  classical exact if z ∈ Hm I p then dpAvoidingCount (Hm I p) z v else 0
/-- Definitional unfolding of `primePathCount`. -/
lemma primePathCount_def (p : ℕ) {I : Type*} (v z : I →₀ ℕ) :
    primePathCount p v z = by
      classical exact if z ∈ Hm I p then dpAvoidingCount (Hm I p) z v else 0 := by rfl
/-- First-passage kernel `κ(v, z) = φ(v, z) mod p ∈ ZMod p` (`def:kernel`). -/
noncomputable def primeKernel (p : ℕ) {I : Type*} (v z : I →₀ ℕ) : ZMod p :=
  (primePathCount p v z : ZMod p)
/-- Definitional unfolding of `primeKernel`. -/
lemma primeKernel_def (p : ℕ) {I : Type*} (v z : I →₀ ℕ) :
    primeKernel p v z = (primePathCount p v z : ZMod p) := by rfl

/-- When `z ∉ H_p`, `primePathCount p v z = 0`. -/
lemma primePathCount_of_not_mem {p : ℕ} {I : Type*} {v z : I →₀ ℕ} (hz : z ∉ Hm I p) :
    primePathCount p v z = 0 := by classical simp only [primePathCount_def, hz, ↓reduceIte]
/-- When `¬ v ≤ z`, `primePathCount p v z = 0`. -/
lemma primePathCount_of_not_le (p : ℕ) {I : Type*} {v z : I →₀ ℕ} (hle : ¬ v ≤ z) :
    primePathCount p v z = 0 := by
  classical
  rw [primePathCount_def]; split_ifs <;> [exact dpAvoidingCount_of_not_le _ hle; rfl]
/-- When `z ∈ H_p`, `primePathCount p z z = 1`. -/
lemma primePathCount_self {p : ℕ} {I : Type*} {z : I →₀ ℕ} (hz : z ∈ Hm I p) :
    primePathCount p z z = 1 := by
  classical simp only [primePathCount_def, hz, ↓reduceIte, dpAvoidingCount_self]
/-- When `v ≠ z` and `v ∈ H_p`, `primePathCount p v z = 0`. -/
lemma primePathCount_of_mem_ne {p : ℕ} {I : Type*} {v z : I →₀ ℕ} (hne : v ≠ z)
    (hv : v ∈ Hm I p) : primePathCount p v z = 0 := by
  classical
  rw [primePathCount_def]; split_ifs
  · by_cases hle : v ≤ z
    · exact dpAvoidingCount_of_mem (lt_of_le_of_ne hle hne) hv
    · exact dpAvoidingCount_of_not_le _ hle
  · rfl
private lemma mem_ContSet_iff_notMem_Hm {I : Type*} (m : ℕ) (x : I →₀ ℕ) :
    x ∈ ContSet I m ↔ x ∉ Hm I m := (mem_ContSet I m x).trans (mem_Hm I m x).not.symm

/-- One-step recurrence for `primePathCount` when `v ∈ ContSet` and `z ∈ Hm`. -/
lemma primePathCount_step {p : ℕ} {I : Type*} [Fintype I] {v z : I →₀ ℕ}
    (hv : v ∈ ContSet I p) (hz : z ∈ Hm I p) :
    primePathCount p v z = ∑ i : I, primePathCount p (v + unitVec i) z := by
  classical
  have hvH : v ∉ Hm I p := (mem_ContSet_iff_notMem_Hm p v).mp hv
  have hne : v ≠ z := fun h ↦ hvH (h ▸ hz)
  by_cases hle : v ≤ z
  · simp only [primePathCount_def, hz, ↓reduceIte]
    rw [dpAvoidingCount_eq_sum_support _ hle]; simp only [hne, ↓reduceIte, hvH]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hli <;> [rfl; exact (dpAvoidingCount_of_not_le _ hli).symm]]
    refine Finset.sum_subset (Finset.subset_univ z.support) fun i _ hi ↦
      dpAvoidingCount_of_not_le _ fun hli ↦ hi (Finsupp.mem_support_iff.mpr <| by
        have := hli i; simp only [Finsupp.add_apply, unitVec_apply, ↓reduceIte] at this; omega)
  · rw [primePathCount_of_not_le p hle]
    exact (Finset.sum_eq_zero fun i _ ↦ primePathCount_of_not_le p fun hli ↦
      hle (le_self_add.trans hli)).symm
/-- At `v = 0` and `z ∈ H_p`, `primePathCount p 0 z = avoidingCount (Hm I p) z`. -/
lemma primePathCount_zero_left {p : ℕ} {I : Type*} {z : I →₀ ℕ} (hz : z ∈ Hm I p) :
    primePathCount p 0 z = avoidingCount (Hm I p) z := by
  classical simp only [primePathCount_def, hz, ↓reduceIte, dpAvoidingCount_zero_eq_avoidingCount]

/-- When `z ∉ H_p`, `primeKernel p v z = 0`. -/
lemma primeKernel_of_not_mem {p : ℕ} {I : Type*} {v z : I →₀ ℕ} (hz : z ∉ Hm I p) :
    primeKernel p v z = 0 := by rw [primeKernel_def, primePathCount_of_not_mem hz, Nat.cast_zero]
/-- When `¬ v ≤ z`, `primeKernel p v z = 0`. -/
lemma primeKernel_of_not_le (p : ℕ) {I : Type*} {v z : I →₀ ℕ} (hle : ¬ v ≤ z) :
    primeKernel p v z = 0 := by rw [primeKernel_def, primePathCount_of_not_le p hle, Nat.cast_zero]
/-- When `z ∈ H_p`, `primeKernel p z z = 1`. -/
lemma primeKernel_self {p : ℕ} {I : Type*} {z : I →₀ ℕ} (hz : z ∈ Hm I p) :
    primeKernel p z z = 1 := by rw [primeKernel_def, primePathCount_self hz, Nat.cast_one]
/-- When `v ≠ z` and `v ∈ H_p`, `primeKernel p v z = 0`. -/
lemma primeKernel_of_mem_ne {p : ℕ} {I : Type*} {v z : I →₀ ℕ} (hne : v ≠ z) (hv : v ∈ Hm I p) :
    primeKernel p v z = 0 := by
  rw [primeKernel_def, primePathCount_of_mem_ne hne hv, Nat.cast_zero]
/-- One-step recurrence for `primeKernel` when `v ∈ ContSet` and `z ∈ Hm`. -/
lemma primeKernel_step {p : ℕ} {I : Type*} [Fintype I] {v z : I →₀ ℕ}
    (hv : v ∈ ContSet I p) (hz : z ∈ Hm I p) :
    primeKernel p v z = ∑ i : I, primeKernel p (v + unitVec i) z := by
  simp_rw [primeKernel_def]; rw [primePathCount_step hv hz, Nat.cast_sum]
/-- At `v = 0`, `primeKernel p 0 z = 0` for every `z : I →₀ ℕ`. -/
theorem primeKernel_zero_left (p : ℕ) {I : Type*} (z : I →₀ ℕ) :
    primeKernel p 0 z = 0 := by
  by_cases hz : z ∈ Hm I p
  · rw [primeKernel_def, primePathCount_zero_left hz]
    have hmod := avoidingCount_modEq_multinomialCoeff_of_dvd (Hm I p) p
      (fun y hy ↦ (mem_Hm I p y).mp hy) z
    exact (ZMod.natCast_eq_zero_iff _ p).mpr ((hmod.dvd_iff dvd_rfl).mpr ((mem_Hm I p z).mp hz))
  · exact primeKernel_of_not_mem hz

/-- Rank reduction modulo `p` (`eq:rank-kernel`): for any `w : List I` with
`wordCounts w ∈ Hm I p`, `(avoidingRank (Hm I p) w : ZMod p)` equals the double sum of
`primeKernel p (wordCounts (w.take t.1) + unitVec i) (wordCounts w)` over `t` and `i < w[t]`. -/
theorem eq_rank_kernel_prime {p : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (w : List I) (hw : wordCounts w ∈ Hm I p) :
    (avoidingRank (Hm I p) w : ZMod p) =
      ∑ t : Fin w.length,
        ∑ i ∈ Finset.univ.filter (· < w[t.1]),
          primeKernel p (wordCounts (w.take t.1) + unitVec i) (wordCounts w) := by
  classical
  have hnat : avoidingRank (Hm I p) w =
      ∑ t : Fin w.length, ∑ i ∈ Finset.univ.filter (· < w[t.1]),
        primePathCount p (wordCounts (w.take t.1) + unitVec i) (wordCounts w) := by
    rw [avoidingRank_eq_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub : (wordCounts w - wordCounts (w.take t.1)).support.filter (· < w[t.1]) ⊆
        Finset.univ.filter (· < w[t.1]) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    rw [Finset.sum_congr rfl (fun _ _ ↦ by simp only [primePathCount_def, hw, ↓reduceIte] :
        ∀ i ∈ (wordCounts w - wordCounts (w.take t.1)).support.filter (· < w[t.1]),
          dpAvoidingCount (Hm I p) (wordCounts w) (wordCounts (w.take t.1) + unitVec i) =
          primePathCount p (wordCounts (w.take t.1) + unitVec i) (wordCounts w))]
    refine Finset.sum_subset hsub fun i hi_univ hi_not ↦ primePathCount_of_not_le p fun hle ↦
      hi_not (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
        have := hle i; simp only [Finsupp.tsub_apply, Finsupp.add_apply, unitVec_apply,
          ↓reduceIte] at this ⊢; omega), (Finset.mem_filter.mp hi_univ).2⟩)
  rw [hnat, Nat.cast_sum]; simp_rw [Nat.cast_sum, primeKernel_def]

end DigitColumnsAndKernel

/-! ### Section operators, carry/certificate kernels, and `lem:kernel-identities` -/

section SectionAndCertificates

/-- Section operator `(𝒮_{a,b} K)(v, z) = K(p • v + colVec a, p • z + colVec b)` on
`ZMod p`-valued kernels. -/
noncomputable def primeSectionOp {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p)
    (K : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) (v z : I →₀ ℕ) : ZMod p :=
  K (p • v + colVec a) (p • z + colVec b)
/-- Definitional unfolding of `primeSectionOp`. -/
lemma primeSectionOp_def {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p)
    (K : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) (v z : I →₀ ℕ) :
    primeSectionOp a b K v z = K (p • v + colVec a) (p • z + colVec b) := by rfl
/-- Additivity of `primeSectionOp` in the kernel argument. -/
lemma primeSectionOp_add {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p)
    (K₁ K₂ : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) :
    primeSectionOp a b (K₁ + K₂) = primeSectionOp a b K₁ + primeSectionOp a b K₂ := by rfl
/-- Homogeneity of `primeSectionOp` in the kernel argument. -/
lemma primeSectionOp_smul {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p) (c : ZMod p)
    (K : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) :
    primeSectionOp a b (c • K) = c • primeSectionOp a b K := by rfl
/-- `primeSectionOp` sends the zero kernel to the zero kernel. -/
lemma primeSectionOp_zero {p : ℕ} {I : Type*} [Fintype I] (a b : I → Fin p) :
    primeSectionOp a b (0 : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) = 0 := by rfl

/-- Carry kernel `D^i(v, z) = 1[v ∈ 𝒞] κ(v + ε^i, z)`. -/
noncomputable def carryKernel (p : ℕ) {I : Type*} (i : I) (v z : I →₀ ℕ) : ZMod p := by
  classical exact if v ∈ ContSet I p then primeKernel p (v + unitVec i) z else 0
/-- Definitional unfolding of `carryKernel`. -/
lemma carryKernel_def (p : ℕ) {I : Type*} (i : I) (v z : I →₀ ℕ) :
    carryKernel p i v z = by
      classical exact if v ∈ ContSet I p then primeKernel p (v + unitVec i) z else 0 := by rfl

/-- Stopping-set diagonal certificate `Δ_H(v, z) = δ_{v=z} 1[z ∈ H_p]`. -/
noncomputable def certH (p : ℕ) {I : Type*} (v z : I →₀ ℕ) : ZMod p := by
  classical exact if v = z ∧ z ∈ Hm I p then 1 else 0
/-- Definitional unfolding of `certH`. -/
lemma certH_def (p : ℕ) {I : Type*} (v z : I →₀ ℕ) :
    certH p v z = by classical exact if v = z ∧ z ∈ Hm I p then 1 else 0 := by rfl

/-- Continuation-set diagonal certificate `Δ_𝒞(v, z) = δ_{v=z} 1[v ∈ 𝒞]`. -/
noncomputable def certC (p : ℕ) {I : Type*} (v z : I →₀ ℕ) : ZMod p := by
  classical exact if v = z ∧ v ∈ ContSet I p then 1 else 0
/-- Definitional unfolding of `certC`. -/
lemma certC_def (p : ℕ) {I : Type*} (v z : I →₀ ℕ) :
    certC p v z = by classical exact if v = z ∧ v ∈ ContSet I p then 1 else 0 := by rfl

/-- Diagonal identity certificate `Δ(v, z) = δ_{v=z}`. -/
noncomputable def certUniv {p : ℕ} {I : Type*} (v z : I →₀ ℕ) : ZMod p := by
  classical exact if v = z then 1 else 0
/-- Definitional unfolding of `certUniv`. -/
lemma certUniv_def {p : ℕ} {I : Type*} (v z : I →₀ ℕ) :
    (certUniv v z : ZMod p) = by classical exact if v = z then 1 else 0 := by rfl

/-- Linear kernel identities (`lem:kernel-identities`):
`Δ = Δ_H + Δ_𝒞` and `κ = ∑ i, D^i + Δ_H`. -/
theorem lem_kernel_identities (p : ℕ) {I : Type*} [Fintype I] :
    ((certUniv : (I →₀ ℕ) → (I →₀ ℕ) → ZMod p) = certH p + certC p) ∧
    (primeKernel p = (∑ i : I, carryKernel p i) + certH p) := by
  classical
  refine ⟨?_, ?_⟩
  · ext v z; simp only [Pi.add_apply, certUniv_def, certH_def, certC_def, mem_ContSet_iff_notMem_Hm]
    by_cases hvz : v = z
    · subst hvz; by_cases hz : v ∈ Hm I p <;> simp [hz]
    · simp [hvz]
  · ext v z; simp only [Pi.add_apply, Finset.sum_apply, carryKernel_def, certH_def]
    by_cases hz : z ∈ Hm I p
    · by_cases hvz : v = z
      · subst hvz
        have hvC : v ∉ ContSet I p := fun hc ↦ (mem_ContSet_iff_notMem_Hm p v).mp hc hz
        simp [hvC, hz, primeKernel_self hz]
      · by_cases hvC : v ∈ ContSet I p
        · simp [hvC, hvz, primeKernel_step hvC hz]
        · have hvH : v ∈ Hm I p := by rwa [mem_ContSet_iff_notMem_Hm, not_not] at hvC
          simp [hvC, hvz, primeKernel_of_mem_ne hvz hvH]
    · simp [primeKernel_of_not_mem hz, hz]

end SectionAndCertificates

/-! ### Digit lemmas (`lem:digit`, `lem:crossing`, `lem:rotation`) -/

section DigitLemmas

private lemma baseDigit_mul_add_zero {p : ℕ} (q r : ℕ) (hr : r < p) :
    baseDigit p 0 (p * q + r) = r := by
  rw [baseDigit_def, pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma baseDigit_mul_add_succ {p : ℕ} (hp : 0 < p) (α q r : ℕ) (hr : r < p) :
    baseDigit p (α + 1) (p * q + r) = baseDigit p α q := by
  rw [baseDigit_def, baseDigit_def, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hp,
    Nat.div_eq_of_lt hr, add_zero]

private lemma sum_baseDigit_zero_nsmul_add {p : ℕ} {I : Type*} (q r : I →₀ ℕ)
    (hr : ∀ i, r i < p) :
    ∑ i ∈ (p • q + r).support, baseDigit p 0 ((p • q + r) i) = monWeight r := by
  classical
  simp_rw [show ∀ i, baseDigit p 0 ((p • q + r) i) = r i from fun i ↦ by
    simpa using baseDigit_mul_add_zero (q i) (r i) (hr i)]
  rw [← Finset.sum_subset (fun i hi ↦ by
    rw [Finsupp.mem_support_iff] at hi ⊢
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; omega)
    fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi, monWeight_def, Finsupp.sum]

private lemma sum_baseDigit_succ_nsmul_add {p : ℕ} {I : Type*} (hp : 0 < p) (α : ℕ)
    (q r : I →₀ ℕ) (hr : ∀ i, r i < p) :
    ∑ i ∈ (p • q + r).support, baseDigit p (α + 1) ((p • q + r) i) =
      ∑ i ∈ q.support, baseDigit p α (q i) := by
  classical
  simp_rw [show ∀ i, baseDigit p (α + 1) ((p • q + r) i) = baseDigit p α (q i) from fun i ↦ by
    simpa using baseDigit_mul_add_succ hp α (q i) (r i) (hr i)]
  exact (Finset.sum_subset (fun i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi ⊢
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact ne_of_gt (add_pos_of_pos_of_nonneg (Nat.mul_pos hp (Nat.pos_of_ne_zero hi))
        (Nat.zero_le _))) fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi,
          baseDigit_zero]).symm

/-- Scaling invariance for `ContSet I p`: `p • x ∈ ContSet I p ↔ x ∈ ContSet I p`. -/
lemma p_nsmul_mem_ContSet_iff {p : ℕ} [Fact p.Prime] {I : Type*} (x : I →₀ ℕ) :
    p • x ∈ ContSet I p ↔ x ∈ ContSet I p := by
  have hp : p.Prime := Fact.out
  rw [mem_ContSet, mem_ContSet, not_prime_dvd_multinomialCoeff_iff,
    not_prime_dvd_multinomialCoeff_iff]
  have hr : ∀ i : I, (0 : I →₀ ℕ) i < p := fun _ ↦ hp.pos
  have h0 : ∑ i ∈ (p • x).support, baseDigit p 0 ((p • x) i) = 0 := by
    simpa using sum_baseDigit_zero_nsmul_add x 0 hr
  have hs : ∀ α : ℕ, ∑ i ∈ (p • x).support, baseDigit p (α + 1) ((p • x) i) =
      ∑ i ∈ x.support, baseDigit p α (x i) := fun α ↦ by
    simpa using sum_baseDigit_succ_nsmul_add hp.pos α x 0 hr
  refine ⟨fun h α ↦ (hs α).symm.trans_lt (h (α + 1)), fun h ↦ ?_⟩
  rintro (_ | α)
  · exact h0.trans_lt hp.pos
  · exact (hs α).trans_lt (h α)

/-- Scaling invariance for `Hm I p`: `p • x ∈ Hm I p ↔ x ∈ Hm I p`. -/
lemma p_nsmul_mem_Hm_iff {p : ℕ} [Fact p.Prime] {I : Type*} (x : I →₀ ℕ) :
    p • x ∈ Hm I p ↔ x ∈ Hm I p := by
  simpa only [mem_ContSet, mem_Hm, not_not] using (p_nsmul_mem_ContSet_iff (p := p) x).not

/-- Digit membership lemma (`lem:digit`, L986–989): for `d : I → Fin p`,
`p • x + colVec d ∈ 𝒞 ↔ |d| ≤ p - 1 ∧ x ∈ 𝒞`, and
`p • x + colVec d ∈ H_p ↔ p ≤ |d| ∨ x ∈ H_p`. -/
theorem lem_digit {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] (x : I →₀ ℕ) (d : I → Fin p) :
    (p • x + colVec d ∈ ContSet I p ↔ monWeight (colVec d) ≤ p - 1 ∧ x ∈ ContSet I p) ∧
    (p • x + colVec d ∈ Hm I p ↔ p ≤ monWeight (colVec d) ∨ x ∈ Hm I p) := by
  have hp : p.Prime := Fact.out; have hlt := colVec_apply_lt d
  have h1 : p • x + colVec d ∈ ContSet I p ↔
      monWeight (colVec d) ≤ p - 1 ∧ x ∈ ContSet I p := by
    rw [mem_ContSet, mem_ContSet, not_prime_dvd_multinomialCoeff_iff,
      not_prime_dvd_multinomialCoeff_iff]
    constructor
    · intro h; have h0 := h 0; rw [sum_baseDigit_zero_nsmul_add x (colVec d) hlt] at h0
      refine ⟨by have := hp.pos; omega, fun α ↦ ?_⟩
      have hα := h (α + 1); rwa [sum_baseDigit_succ_nsmul_add hp.pos α x (colVec d) hlt] at hα
    · rintro ⟨hd, hx⟩ (_ | α)
      · rw [sum_baseDigit_zero_nsmul_add x (colVec d) hlt]; have := hp.pos; omega
      · rw [sum_baseDigit_succ_nsmul_add hp.pos α x (colVec d) hlt]; exact hx α
  have h2 : p • x + colVec d ∈ Hm I p ↔ p ≤ monWeight (colVec d) ∨ x ∈ Hm I p := by
    have hnot := h1.not
    simp only [mem_ContSet, not_not, not_and_or] at hnot
    rw [← mem_Hm, ← mem_Hm] at hnot
    exact hnot.trans (or_congr_left ⟨fun h ↦ by have := hp.pos; omega,
      fun h ↦ by have := hp.pos; omega⟩)
  exact ⟨h1, h2⟩

/-- Crossing lemma (`lem:crossing`, L997–1000): if `x ∈ 𝒞` and `p ∣ |x|`, then `p` divides every
coordinate of `x`, so `x = p • x'` for some `x' ∈ 𝒞`. -/
theorem lem_crossing {p : ℕ} [Fact p.Prime] {I : Type*} {x : I →₀ ℕ}
    (hx : x ∈ ContSet I p) (hdvd : p ∣ monWeight x) :
    (∀ i, p ∣ x i) ∧ ∃ x' ∈ ContSet I p, x = p • x' := by
  have hlt : ∑ i ∈ x.support, baseDigit p 0 (x i) < p :=
    (not_prime_dvd_multinomialCoeff_iff x).mp ((mem_ContSet _ _ _).mp hx) 0
  have hmod : (∑ i ∈ x.support, baseDigit p 0 (x i)) % p = 0 := by
    have hs : ∀ i ∈ x.support, baseDigit p 0 (x i) = x i % p := fun _ _ ↦ by simp [baseDigit_def]
    rw [Finset.sum_congr rfl hs, ← Finset.sum_nat_mod,
      show ∑ i ∈ x.support, x i = monWeight x by rw [monWeight_def, Finsupp.sum]]
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hsum0 : ∑ i ∈ x.support, baseDigit p 0 (x i) = 0 := by rw [← Nat.mod_eq_of_lt hlt, hmod]
  have hdvd_i : ∀ i, p ∣ x i := fun i ↦ by
    by_cases hi : i ∈ x.support
    · have h0 := Finset.sum_eq_zero_iff.mp hsum0 i hi
      simp only [baseDigit_def, pow_zero, Nat.div_one] at h0; exact Nat.dvd_of_mod_eq_zero h0
    · rw [Finsupp.notMem_support_iff.mp hi]; exact dvd_zero p
  let x' : I →₀ ℕ := x.mapRange (· / p) (Nat.zero_div p)
  have hxeq : x = p • x' := by
    ext i; simp only [Finsupp.smul_apply, smul_eq_mul, x', Finsupp.mapRange_apply]
    exact (Nat.mul_div_cancel' (hdvd_i i)).symm
  exact ⟨hdvd_i, x', (p_nsmul_mem_ContSet_iff x').mp (hxeq ▸ hx), hxeq⟩

private lemma wordCounts_rotate {I : Type*} (w : List I) (n : ℕ) :
    wordCounts (w.rotate n) = wordCounts w := by
  rw [wordCounts_def, wordCounts_def]; exact ((List.rotate_perm w n).map unitVec).sum_eq

/-- Explicit cyclic rotation `AddAction` of `ZMod p` on `{w : List I // wordCounts w = e}` when
`monWeight e = p`. -/
@[instance_reducible]
def rotationAddAction {p : ℕ} [Fact p.Prime] {I : Type*} {e : I →₀ ℕ} (he : monWeight e = p) :
    AddAction (ZMod p) {w : List I // wordCounts w = e} where
  vadd g w := ⟨w.1.rotate g.val, (wordCounts_rotate w.1 g.val).trans w.2⟩
  zero_vadd w := Subtype.ext <| by
    change w.1.rotate (0 : ZMod p).val = w.1
    simp only [ZMod.val_zero, List.rotate_zero]
  add_vadd g₁ g₂ w := Subtype.ext <| by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hlen : w.1.length = p := by rw [← monWeight_wordCounts, w.2, he]
    change w.1.rotate (g₁ + g₂).val = (w.1.rotate g₂.val).rotate g₁.val
    rw [ZMod.val_add, show (g₁.val + g₂.val) % p = (g₁.val + g₂.val) % w.1.length by rw [hlen],
      List.rotate_mod, List.rotate_rotate, Nat.add_comm]

/-- Explicit `List.rotate` formula for `rotationAddAction`. -/
@[simp] lemma rotationAddAction_vadd_val {p : ℕ} [Fact p.Prime] {I : Type*} {e : I →₀ ℕ}
    (he : monWeight e = p) (g : ZMod p) (w : {w : List I // wordCounts w = e}) :
    ((rotationAddAction he).vadd g w).1 = w.1.rotate g.val := by rfl

private lemma wordCounts_replicate {I : Type*} (n : ℕ) (a : I) :
    wordCounts (List.replicate n a) = n • unitVec a := by
  induction n with | zero => simp | succ n ih =>
    rw [List.replicate_succ, wordCounts_cons, ih, succ_nsmul, add_comm]

/-- Rotation lemma (`lem:rotation`, L1009–1015):
1. If `|e| ≤ p - 1`, then `¬ p ∣ c(e)`.
2. If `∀ i, e i < p` and `|e| = p`, then `e` is mixed (`∃ i ≠ j, 0 < e i ∧ 0 < e j`),
   `rotationAddAction` is free on `{w : List I // wordCounts w = e}`, and `p ∣ c(e)`. -/
theorem lem_rotation {p : ℕ} [Fact p.Prime] {I : Type*} :
    (∀ e : I →₀ ℕ, monWeight e ≤ p - 1 → ¬ p ∣ multinomialCoeff e) ∧
    (∀ e : I →₀ ℕ, (∀ i, e i < p) → ∀ he : monWeight e = p,
      (∃ i j : I, i ≠ j ∧ 0 < e i ∧ 0 < e j) ∧
      (∀ g : ZMod p, g ≠ 0 → ∀ w : {w : List I // wordCounts w = e},
        (rotationAddAction he).vadd g w ≠ w) ∧
      p ∣ multinomialCoeff e) := by
  classical
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun e he_le hdvd ↦ ?_, fun e he_lt he_wt ↦ ?_⟩
  · have hfac : p ∣ Nat.factorial (monWeight e) :=
      (multinomialCoeff_spec e) ▸ dvd_mul_of_dvd_right hdvd _
    have hle := (Nat.Prime.dvd_factorial hp).mp hfac; have := hp.pos; omega
  · have hmixed : ∃ i j : I, i ≠ j ∧ 0 < e i ∧ 0 < e j := by
      have hne0 : e ≠ 0 :=
        fun hz ↦ hp.ne_zero (by rw [hz, monWeight_zero] at he_wt; exact he_wt.symm)
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hi_pos : 0 < e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      by_contra hnot; push Not at hnot
      have hsupp : e.support ⊆ {i} := fun j hj ↦ by
        rw [Finset.mem_singleton]; by_contra hji
        exact Finsupp.mem_support_iff.mp hj (Nat.eq_zero_of_le_zero (hnot i j (Ne.symm hji) hi_pos))
      have hwt_i : monWeight e = e i := by
        rw [monWeight_def, Finsupp.sum, Finset.sum_subset hsupp fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj, Finset.sum_singleton]
      exact (he_lt i).ne (hwt_i.symm.trans he_wt)
    have hfree : ∀ g : ZMod p, g ≠ 0 → ∀ w : {w : List I // wordCounts w = e},
        (rotationAddAction he_wt).vadd g w ≠ w := fun g hg w hfix ↦ by
      let _ := rotationAddAction he_wt; change g +ᵥ w = w at hfix
      have hnsmul : ∀ n : ℕ, (n • g) +ᵥ w = w := fun n ↦ by
        induction n with | zero => simp | succ n ih => rw [succ_nsmul, add_vadd, hfix, ih]
      have hg_pos : 0 < g.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero g).not.mpr hg)
      have hgcd : Nat.gcd g.val p = 1 :=
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hg_pos (ZMod.val_lt g))).symm.gcd_eq_one
      have hinv : (g⁻¹).val • g = (1 : ZMod p) := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]
      have h1 : (1 : ZMod p) +ᵥ w = w := hinv ▸ hnsmul (g⁻¹).val
      have hj_vadd : ∀ j : ℕ, (j : ZMod p) +ᵥ w = w := fun j ↦ by
        induction j with | zero => simp | succ j ih => rw [Nat.cast_succ, add_vadd, h1, ih]
      have hlen : w.1.length = p := by rw [← monWeight_wordCounts, w.2, he_wt]
      let a₀ : I := w.1[0]'(hlen ▸ hp.pos)
      have hrot_j : ∀ (j : ℕ) (hj : j < w.1.length), w.1[j] = a₀ := fun j hj ↦ by
        have hfix_j : w.1.rotate j = w.1 := by
          have hv : w.1.rotate (j : ZMod p).val = w.1 := congrArg Subtype.val (hj_vadd j)
          rwa [ZMod.val_natCast_of_lt (hlen ▸ hj)] at hv
        have h0_lt : 0 < (w.1.rotate j).length := by rw [List.length_rotate, hlen]; exact hp.pos
        exact Option.some.inj <| calc
          (some (w.1[j]'hj) : Option I) = (w.1.rotate j)[0]? := by
            rw [List.getElem?_eq_getElem h0_lt, List.getElem_rotate]
            simp only [Nat.zero_add, Nat.mod_eq_of_lt hj]
          _ = w.1[0]? := by rw [hfix_j]
          _ = some a₀ := List.getElem?_eq_getElem (hlen ▸ hp.pos)
      have hrep : w.1 = List.replicate p a₀ := List.eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; exact hrot_j j hj⟩
      have hea₀ : e a₀ = p := by
        rw [← w.2, hrep, wordCounts_replicate, Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
        simp only [↓reduceIte, mul_one]
      exact (he_lt a₀).ne hea₀
    let _ := rotationAddAction he_wt; let W := {w : List I // wordCounts w = e}
    have horb : ∀ ω : AddAction.orbitRel.Quotient (ZMod p) W,
        AddAction.orbit (ZMod p) ω.out ≃ ZMod p := fun ω ↦
      (Equiv.ofBijective (fun g : ZMod p ↦
        (⟨g +ᵥ ω.out, AddAction.mem_orbit ω.out g⟩ : AddAction.orbit (ZMod p) ω.out))
        ⟨fun g₁ g₂ h ↦ by
          have h' : g₁ +ᵥ ω.out = g₂ +ᵥ ω.out := congrArg Subtype.val h
          have h0 : (-g₂ + g₁) +ᵥ ω.out = ω.out := by
            rw [add_vadd, h', ← add_vadd, neg_add_cancel, zero_vadd]
          by_contra hne
          exact hfree (-g₂ + g₁) (fun hz ↦ hne (neg_add_eq_zero.mp hz).symm) ω.out h0,
         fun ⟨_, hy⟩ ↦ let ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp hy; ⟨g, Subtype.ext hg⟩⟩).symm
    have heqv : W ≃ AddAction.orbitRel.Quotient (ZMod p) W × ZMod p :=
      (AddAction.selfEquivSigmaOrbits (ZMod p) W).trans
        ((Equiv.sigmaCongrRight horb).trans (Equiv.sigmaEquivProd _ _))
    have hdvd : p ∣ multinomialCoeff e := by
      rw [← card_wordCounts_eq_multinomialCoeff e]; change p ∣ Nat.card W
      rw [Nat.card_congr heqv, Nat.card_prod,
        show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card, ZMod.card p]]
      exact dvd_mul_left p _
    exact ⟨hmixed, hfree, hdvd⟩

end DigitLemmas

/-! ### Localization lemmas (`lem:upper`, `lem:lower`, `lem:head`, `lem:contraction`) -/

section LocalizationLemmas

private lemma mod_colVec_le_sub_one {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {y : I →₀ ℕ}
    (hyC : y ∈ ContSet I p) :
    monWeight (colVec fun i ↦ (⟨y i % p, Nat.mod_lt (y i) (Fact.out : p.Prime).pos⟩ : Fin p)) ≤
      p - 1 := by
  have hlt := (not_prime_dvd_multinomialCoeff_iff y).mp ((mem_ContSet _ _ _).mp hyC) 0
  have hr_sum : ∑ i ∈ y.support, baseDigit p 0 (y i) =
      monWeight
        (colVec fun i ↦ (⟨y i % p, Nat.mod_lt (y i) (Fact.out : p.Prime).pos⟩ : Fin p)) := by
    rw [monWeight_colVec]
    calc ∑ i ∈ y.support, baseDigit p 0 (y i)
        = ∑ i ∈ y.support, y i % p :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [baseDigit_def, pow_zero, Nat.div_one]
      _ = ∑ i : I, y i % p :=
          Finset.sum_subset (Finset.subset_univ y.support) fun i _ hi ↦ by
            rw [Finsupp.notMem_support_iff.mp hi, Nat.zero_mod]
  rw [hr_sum] at hlt; omega

/-- Upper localization lemma (`lem:upper`, L1021–1028): for `ζ = p • z + colVec b`:
1. If `y ≤ ζ` and `p ∣ y i` for all `i`, then `y = p • w` for some `w ≤ z`.
2. If `y ≤ ζ`, `y ∈ 𝒞`, and `p * |z| < |y|`, then `y = p • z + colVec r` for some `r ≤ b`
   with `|r| = |y| - p * |z| ≤ p - 1`. -/
theorem lem_upper {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {z y : I →₀ ℕ}
    {b : I → Fin p} :
    (y ≤ p • z + colVec b → (∀ i, p ∣ y i) → ∃ w ≤ z, y = p • w) ∧
    (y ≤ p • z + colVec b → y ∈ ContSet I p → p * monWeight z < monWeight y →
      ∃ r : I → Fin p, y = p • z + colVec r ∧ r ≤ b ∧
        monWeight (colVec r) = monWeight y - p * monWeight z ∧ monWeight (colVec r) ≤ p - 1) := by
  have hp : p.Prime := Fact.out
  have hpart1 : ∀ y : I →₀ ℕ, y ≤ p • z + colVec b → (∀ i, p ∣ y i) →
      ∃ w ≤ z, y = p • w := fun y hy hdvd ↦ by
    let w : I →₀ ℕ := y.mapRange (· / p) (Nat.zero_div p)
    have hy_eq : y = p • w := by
      ext i; simp only [Finsupp.smul_apply, smul_eq_mul, w, Finsupp.mapRange_apply]
      exact (Nat.mul_div_cancel' (hdvd i)).symm
    refine ⟨w, fun i ↦ ?_, hy_eq⟩
    have h1 := hy i; simp only [hy_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      colVec_apply] at h1
    have h2 : p * w i < p * (z i + 1) := by have := (b i).isLt; rw [Nat.mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h2)
  refine ⟨hpart1 y, fun hy hyC hwt ↦ ?_⟩
  let q : I →₀ ℕ := y.mapRange (· / p) (Nat.zero_div p)
  let r : I → Fin p := fun i ↦ ⟨y i % p, Nat.mod_lt (y i) hp.pos⟩
  have hy_eq : y = p • q + colVec r := by
    ext i; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply, q,
      Finsupp.mapRange_apply, r]; exact (Nat.div_add_mod (y i) p).symm
  have hr_wt : monWeight (colVec r) ≤ p - 1 := mod_colVec_le_sub_one hyC
  have hq_le_z : q ≤ z := by
    obtain ⟨w, hwz, hpw⟩ := hpart1 (p • q) (le_trans le_self_add (hy_eq ▸ hy))
      fun i ↦ by simp only [Finsupp.smul_apply, smul_eq_mul, dvd_mul_right]
    have hqw : q = w := by
      ext i; exact Nat.eq_of_mul_eq_mul_left hp.pos (congrArg (fun f : I →₀ ℕ ↦ f i) hpw)
    rwa [hqw]
  have hwt_y : monWeight y = p * monWeight q + monWeight (colVec r) := by
    rw [hy_eq, monWeight_add, monWeight_nsmul]
  have hwt_zq : monWeight z ≤ monWeight q := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left
    (by rw [Nat.mul_add, mul_one]; omega : p * monWeight z < p * (monWeight q + 1)))
  have hqz : q = z := by
    by_contra hne; exact (monWeight_lt_of_lt (lt_of_le_of_ne hq_le_z hne)).not_ge hwt_zq
  subst hqz
  refine ⟨r, hy_eq, (colVec_le_iff r b).mp fun i ↦ ?_, Nat.eq_sub_of_add_eq' hwt_y.symm, hr_wt⟩
  have hi := hy i; simp only [hy_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
  exact Nat.add_le_add_iff_left.mp hi

/-- Lower localization lemma (`lem:lower`, L1030–1037): for `w₀ = p • v + colVec a`, if
`w₀ ≤ y`, `y ∈ 𝒞`, and `|y| < p * |v| + p`, then `y = p • v + colVec r` for some `a ≤ r`
with `|r| = |y| - p * |v| ≤ p - 1`. -/
theorem lem_lower {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {v y : I →₀ ℕ}
    {a : I → Fin p} (hle : p • v + colVec a ≤ y) (hyC : y ∈ ContSet I p)
    (hwt : monWeight y < p * monWeight v + p) :
    ∃ r : I → Fin p, y = p • v + colVec r ∧ a ≤ r ∧
      monWeight (colVec r) = monWeight y - p * monWeight v ∧ monWeight (colVec r) ≤ p - 1 := by
  have hp : p.Prime := Fact.out
  let q : I →₀ ℕ := y.mapRange (· / p) (Nat.zero_div p)
  let r : I → Fin p := fun i ↦ ⟨y i % p, Nat.mod_lt (y i) hp.pos⟩
  have hy_eq : y = p • q + colVec r := by
    ext i; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply, q,
      Finsupp.mapRange_apply, r]; exact (Nat.div_add_mod (y i) p).symm
  have hr_wt : monWeight (colVec r) ≤ p - 1 := mod_colVec_le_sub_one hyC
  have hv_le_q : v ≤ q := fun i ↦ by
    have h1 := hle i; rw [hy_eq] at h1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply] at h1
    dsimp only [r] at h1
    have h2 : p * v i < p * (q i + 1) := by
      have := Nat.mod_lt (y i) hp.pos; rw [Nat.mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h2)
  have hwt_y : monWeight y = p * monWeight q + monWeight (colVec r) := by
    rw [hy_eq, monWeight_add, monWeight_nsmul]
  have hq_le_v : monWeight q ≤ monWeight v := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left
    (by rw [Nat.mul_add, mul_one]; omega : p * monWeight q < p * (monWeight v + 1)))
  have hqv : q = v := by
    by_contra hne
    exact (monWeight_lt_of_lt (lt_of_le_of_ne hv_le_q (Ne.symm hne))).not_ge hq_le_v
  subst hqv
  refine ⟨r, hy_eq, (colVec_le_iff a r).mp fun i ↦ ?_, Nat.eq_sub_of_add_eq' hwt_y.symm, hr_wt⟩
  have hi := hle i; simp only [hy_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hi
  exact Nat.add_le_add_iff_left.mp hi

/-- Conversion of avoiding-path avoidance `∉ Hm I p \ {z}` to continuation membership
`∈ ContSet I p` for strictly intermediate steps of a path from `w₀` to `z`. -/
lemma avoiding_mem_ContSet_of_notMem_diff {p : ℕ} {I : Type*} {w₀ z : I →₀ ℕ} (hle : w₀ ≤ z)
    {u : List I} (hu : wordCounts u = z - w₀)
    (hav : ∀ m < u.length, w₀ + wordCounts (u.take m) ∉ Hm I p \ {z}) :
    ∀ m < u.length, w₀ + wordCounts (u.take m) ∈ ContSet I p := fun m hm ↦ by
  rw [mem_ContSet, ← mem_Hm]; intro hmH; refine hav m hm ⟨hmH, fun heq ↦ ?_⟩
  have hwt := congrArg monWeight heq; have hwt_z := congrArg monWeight (add_tsub_cancel_of_le hle)
  rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hm.le] at hwt
  rw [monWeight_add, ← hu, monWeight_wordCounts] at hwt_z; omega

private lemma eq_replicate_of_wordCounts_ge {I : Type*} {b : List I} {a : I}
    (h : b.length ≤ wordCounts b a) : b = List.replicate b.length a := by
  classical
  have hle_wt : wordCounts b a ≤ b.length := by
    rw [← monWeight_wordCounts b, monWeight_def, Finsupp.sum]
    exact if ha : a ∈ (wordCounts b).support then Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
      else by rw [Finsupp.notMem_support_iff.mp ha]; exact Nat.zero_le _
  have heq : wordCounts b a = b.length := le_antisymm hle_wt h; clear h hle_wt
  induction b with | nil => rfl | cons x t ih =>
    rw [wordCounts_cons, Finsupp.add_apply, unitVec_apply, List.length_cons] at heq
    have ht : wordCounts t a ≤ t.length := by
      rw [← monWeight_wordCounts t, monWeight_def, Finsupp.sum]
      exact if ha : a ∈ (wordCounts t).support then
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
      else by rw [Finsupp.notMem_support_iff.mp ha]; exact Nat.zero_le _
    rcases eq_or_ne x a with rfl | hxa
    · simp only [↓reduceIte] at heq; rw [List.length_cons, List.replicate_succ]
      exact congrArg (x :: ·) (ih (le_antisymm ht (by omega)))
    · simp only [hxa, ↓reduceIte, zero_add] at heq; omega

/-- Pure-head lemma (`lem:head`, L1041–1048): if an avoiding path `u` from `w₀ = p • v + colVec a`
(`a ≠ 0`) contains a point `y = w₀ + wordCounts (u.take s)` at level `p * |v| + p` with all
coordinates divisible by `p`, then `a = k • ε^j` for some `1 ≤ k ≤ p - 1`, `s = p - k`, the first
`p - k` steps of `u` equal `j`, `y = p • (v + ε^j)`, and every prefix point below `y` has the
form `p • v + (k + m) • ε^j` and lies in `𝒞` iff `v ∈ 𝒞`. -/
theorem lem_head {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] {v : I →₀ ℕ} {a : I → Fin p}
    (ha : a ≠ 0) {u : List I}
    (hav : ∀ m < u.length, (p • v + colVec a) + wordCounts (u.take m) ∈ ContSet I p)
    {s : ℕ} (hs_le : s ≤ u.length)
    (hy_wt : monWeight ((p • v + colVec a) + wordCounts (u.take s)) = p * monWeight v + p)
    (hy_dvd : ∀ i, p ∣ ((p • v + colVec a) + wordCounts (u.take s)) i) :
    ∃ j : I, ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ colVec a = k • unitVec j ∧ s = p - k ∧
      (∀ t < p - k, u[t]? = some j) ∧
      (p • v + colVec a) + wordCounts (u.take s) = p • (v + unitVec j) ∧
      ∀ m ≤ p - k, m < u.length →
        (p • v + colVec a) + wordCounts (u.take m) = p • v + (k + m) • unitVec j ∧
          ((p • v + colVec a) + wordCounts (u.take m) ∈ ContSet I p ↔ v ∈ ContSet I p) := by
  classical
  have hp : p.Prime := Fact.out; let w₀ := p • v + colVec a; let y := w₀ + wordCounts (u.take s)
  have hy_wt' : monWeight y = p * monWeight v + p := hy_wt
  have hy_dvd' : ∀ i, p ∣ y i := hy_dvd
  have hs_pos : 0 < s := by
    by_contra hs0; obtain rfl : s = 0 := Nat.eq_zero_of_le_zero (by omega)
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by by_contra hnot; push Not at hnot; exact ha (funext hnot)
    have hdvd_i := hy_dvd' i
    rw [show y = w₀ by simp only [y, List.take_zero, wordCounts_nil, add_zero]] at hdvd_i
    simp only [w₀, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply] at hdvd_i
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
      ((Nat.dvd_add_right (dvd_mul_right p (v i))).mp hdvd_i)) (not_le_of_gt (a i).isLt)
  have hu_pos : 0 < u.length := lt_of_lt_of_le hs_pos hs_le
  have hvC : v ∈ ContSet I p := by
    have h0 := hav 0 hu_pos
    simp only [List.take_zero, wordCounts_nil, add_zero] at h0
    exact ((lem_digit v a).1.mp h0).2
  have hs1_lt : s - 1 < u.length := by omega
  let j : I := u[s - 1]; let y' := w₀ + wordCounts (u.take (s - 1))
  have hy'_step : y = y' + unitVec j := by
    have htake : u.take s = u.take (s - 1) ++ [j] := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem hs1_lt, Option.toList_some]
    simp only [y, y', htake, wordCounts_append, wordCounts_cons, wordCounts_nil, add_zero,
      add_assoc]
  have hy'_wt : monWeight y' < p * monWeight v + p := by
    have h1 : monWeight y = monWeight y' + 1 := by rw [hy'_step, monWeight_add, monWeight_unitVec]
    rw [hy_wt'] at h1; omega
  obtain ⟨r, hy'_eq, har, _, _⟩ := lem_lower (v := v) (a := a)
    (le_self_add : w₀ ≤ y') (hav (s - 1) hs1_lt) hy'_wt
  have hy'_eq' : y' = p • v + colVec r := hy'_eq
  have hy_eq_r : y = p • v + colVec r + unitVec j := by rw [hy'_step, hy'_eq']
  have hr_eq : colVec r = (p - 1) • unitVec j := by
    ext i; have hdvd_i := hy_dvd' i; rw [hy_eq_r] at hdvd_i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, colVec_apply,
      unitVec_apply] at hdvd_i ⊢
    have hlt_r : (r i : ℕ) < p := (r i).isLt
    have hdiv : p ∣ (r i : ℕ) + (if j = i then 1 else 0) := by
      rw [add_assoc] at hdvd_i
      exact (Nat.dvd_add_right (dvd_mul_right p (v i))).mp hdvd_i
    split_ifs with hji
    · subst hji; simp only [↓reduceIte] at hdiv
      have hge_p : p ≤ (r j : ℕ) + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdiv; omega
    · simp only [hji, ↓reduceIte, add_zero] at hdiv
      exact Nat.eq_zero_of_dvd_of_lt hdiv hlt_r
  have hy_p : y = p • (v + unitVec j) := by
    rw [hy_eq_r, hr_eq, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hp.pos, smul_add]
  let k : ℕ := (a j : ℕ); have hk_le : k ≤ p - 1 := Nat.le_pred_of_lt (a j).isLt
  have ha_eq : colVec a = k • unitVec j := by
    ext i; have hle_i := (colVec_le_iff a r).mpr har i; rw [hr_eq] at hle_i
    simp only [Finsupp.smul_apply, smul_eq_mul, colVec_apply, unitVec_apply] at hle_i ⊢
    split_ifs with hji
    · subst hji; rw [mul_one]
    · simp only [hji, ↓reduceIte, mul_zero, Nat.le_zero] at hle_i; rw [hle_i, mul_zero]
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hkz : k = 0 := by omega
    have ha0 : colVec a = 0 := by rw [ha_eq, hkz, zero_smul]
    exact ha (colVec_injective (by have : NeZero p := ⟨hp.ne_zero⟩; rw [ha0, colVec_zero]))
  have hs_eq : s = p - k := by
    have h2 : monWeight y = monWeight w₀ + s := by
      rw [show y = w₀ + wordCounts (u.take s) from rfl, monWeight_add, monWeight_wordCounts,
        List.length_take_of_le hs_le]
    have hw₀_wt : monWeight w₀ = p * monWeight v + k := by
      rw [show w₀ = p • v + colVec a from rfl, monWeight_add, monWeight_nsmul, ha_eq,
        monWeight_nsmul, monWeight_unitVec, mul_one]
    rw [h2, hw₀_wt] at hy_wt'; omega
  have htake_wc : wordCounts (u.take s) = (p - k) • unitVec j := add_left_cancel <| by
    rw [← show y = w₀ + wordCounts (u.take s) from rfl, hy_p, smul_add,
      show w₀ = p • v + colVec a from rfl, ha_eq, add_assoc, ← add_smul,
      Nat.add_sub_cancel' (by omega : k ≤ p)]
  have htake_rep : u.take s = List.replicate s j := by
    have hlen_s : (u.take s).length = s := List.length_take_of_le hs_le
    refine (eq_replicate_of_wordCounts_ge (b := u.take s) (a := j) ?_).trans (by rw [hlen_s])
    rw [hlen_s, htake_wc, hs_eq, Finsupp.smul_apply, smul_eq_mul, unitVec_apply]
    simp only [↓reduceIte, mul_one]; exact le_rfl
  refine ⟨j, k, hk_pos, hk_le, ha_eq, hs_eq, fun t ht ↦ ?_, hy_p, fun m hm_le hm_lt ↦ ?_⟩
  · have ht_s : t < s := hs_eq ▸ ht
    rw [← List.getElem?_take_of_lt ht_s, htake_rep, List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd ht_s h)]
  · have hm_s : m ≤ s := hs_eq ▸ hm_le
    have htake_m : u.take m = List.replicate m j := calc
      u.take m = (u.take s).take m := by rw [List.take_take, min_eq_left hm_s]
      _ = List.replicate m j := by rw [htake_rep, List.take_replicate, min_eq_left hm_s]
    have hpt : w₀ + wordCounts (u.take m) = p • v + (k + m) • unitVec j := by
      rw [htake_m, wordCounts_replicate, show w₀ = p • v + colVec a from rfl, ha_eq, add_assoc,
        ← add_smul]
    exact ⟨hpt, ⟨fun _ ↦ hvC, fun _ ↦ hav m hm_lt⟩⟩

private def stutter {I : Type*} (p : ℕ) (u : List I) : List I := u.flatMap (List.replicate p)
private lemma stutter_cons {I : Type*} (p : ℕ) (a : I) (u : List I) :
    stutter p (a :: u) = List.replicate p a ++ stutter p u := rfl
private lemma stutter_append {I : Type*} (p : ℕ) (u v : List I) :
    stutter p (u ++ v) = stutter p u ++ stutter p v := List.flatMap_append
private lemma length_stutter {I : Type*} (p : ℕ) (u : List I) :
    (stutter p u).length = p * u.length := by
  induction u with | nil => simp [stutter] | cons _ _ ih =>
    rw [stutter_cons, List.length_append, List.length_replicate, ih, List.length_cons]; ring
private lemma wordCounts_stutter {I : Type*} (p : ℕ) (u : List I) :
    wordCounts (stutter p u) = p • wordCounts u := by
  induction u with | nil => simp [stutter] | cons _ _ ih =>
    rw [stutter_cons, wordCounts_append, wordCounts_replicate, ih, wordCounts_cons, smul_add]
private lemma stutter_injective {I : Type*} {p : ℕ} (hp : 0 < p) :
    Function.Injective (stutter p : List I → List I) := by
  intro u₁; induction u₁ with
  | nil => intro u₂ h; have hl := congrArg List.length h
           rw [show stutter p [] = [] from rfl, List.length_nil, length_stutter, eq_comm,
             Nat.mul_eq_zero] at hl
           exact (List.length_eq_zero_iff.mp (hl.resolve_left hp.ne')).symm
  | cons a t₁ ih =>
    rintro (_ | ⟨b, t₂⟩) h
    · have hl := congrArg List.length h
      rw [length_stutter, length_stutter, List.length_cons, List.length_nil, mul_zero] at hl
      exact absurd hl (Nat.mul_pos hp (Nat.succ_pos _)).ne'
    · have h0 : a = b := by
        obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simpa [stutter_cons, List.replicate_succ] using congrArg List.head? h
      subst h0; have hd := congrArg (List.drop p) h
      simp only [stutter_cons, List.drop_left' List.length_replicate] at hd; rw [ih hd]
private lemma take_stutter_mul {I : Type*} (p : ℕ) (u : List I) (k : ℕ) :
    (stutter p u).take (k * p) = stutter p (u.take k) := by
  induction k generalizing u with | zero => simp [stutter] | succ k ih =>
    cases u with | nil => simp [stutter] | cons a t =>
      simp only [List.take_succ_cons, stutter_cons]
      have hl : (List.replicate p a).length = p := List.length_replicate
      rw [Nat.succ_mul, Nat.add_comm (k * p) p, List.take_append, List.take_of_length_le
        (by rw [hl]; exact Nat.le_add_right _ _), hl, Nat.add_sub_cancel_left]
      exact congrArg (List.replicate p a ++ ·) (ih t)
private lemma take_stutter_of_lt {I : Type*} {p : ℕ} (hp : 0 < p) (u : List I) {t : ℕ}
    (ht : t < p * u.length) : (stutter p u).take t = stutter p (u.take (t / p)) ++
      List.replicate (t % p) (u[t / p]'(Nat.div_lt_of_lt_mul ht)) := by
  set k := t / p; set s := t % p
  have hk : k < u.length := Nat.div_lt_of_lt_mul ht; have hs : s < p := Nat.mod_lt t hp
  have hl : (stutter p (u.take k)).length = k * p := by
    rw [length_stutter, List.length_take_of_le hk.le, mul_comm]
  conv_lhs => rw [show u = u.take k ++ u[k] :: u.drop (k + 1) by
    conv_lhs => rw [← List.take_append_drop k u, List.drop_eq_getElem_cons hk], stutter_append,
    stutter_cons, show t = k * p + s by rw [mul_comm]; exact (Nat.div_add_mod t p).symm]
  rw [List.take_append, List.take_of_length_le (by rw [hl]; exact Nat.le_add_right _ _), hl,
    Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp [hs.le]),
    List.take_replicate, min_eq_left hs.le]
private lemma p_nsmul_add_notMem_Hm {p : ℕ} [Fact p.Prime] {I : Type*} {q r : I →₀ ℕ}
    (hq : q ∉ Hm I p) (hr : monWeight r < p) : p • q + r ∉ Hm I p := by
  classical
  have hp : p.Prime := Fact.out; rw [mem_Hm, not_prime_dvd_multinomialCoeff_iff] at hq ⊢
  have hri : ∀ i : I, r i < p := fun i ↦ lt_of_le_of_lt (by
    rw [monWeight_def, Finsupp.sum]
    exact if hi : i ∈ r.support then Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _) hr
  rintro (_ | α)
  · rw [sum_baseDigit_zero_nsmul_add q r hri]; exact hr
  · rw [sum_baseDigit_succ_nsmul_add hp.pos α q r hri]; exact hq α
private lemma exists_stutter_take_of_avoiding_shift {p : ℕ} [Fact p.Prime] {I : Type*}
    (u : I →₀ ℕ) {w : List I} {k : ℕ} (hk : k * p ≤ w.length)
    (havoid : ∀ j < k, p • u + wordCounts (w.take ((j + 1) * p)) ∉ Hm I p) :
    ∃ v : List I, v.length = k ∧ stutter p v = w.take (k * p) := by
  have hp : p.Prime := Fact.out; induction k with
  | zero => exact ⟨[], rfl, by simp [stutter]⟩
  | succ k ih =>
    obtain ⟨v, hv_len, hv_eq⟩ := ih (le_trans (Nat.mul_le_mul_right p (Nat.le_succ k)) hk)
      fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)
    set b : List I := (w.drop (k * p)).take p
    have hb_len : b.length = p := by
      rw [List.length_take_of_le]; rw [List.length_drop]; rw [Nat.succ_mul] at hk; omega
    have htake : w.take ((k + 1) * p) = w.take (k * p) ++ b := by
      have hl : (w.take (k * p)).length = k * p :=
        List.length_take_of_le (le_trans (Nat.mul_le_mul_right p (Nat.le_succ k)) hk)
      conv_lhs => rw [← List.take_append_drop (k * p) w, Nat.succ_mul]
      rw [List.take_append, List.take_of_length_le (by rw [hl]; exact Nat.le_add_right _ _), hl,
        Nat.add_sub_cancel_left]
    have hrep : ∃ a : I, b = List.replicate p a := by
      by_contra hnot
      have hlt : ∀ i, wordCounts b i < p := fun i ↦
        lt_of_not_ge fun hge ↦ hnot ⟨i, hb_len ▸ eq_replicate_of_wordCounts_ge (hb_len ▸ hge)⟩
      refine havoid k (Nat.lt_succ_self k) ?_
      rw [htake, wordCounts_append, ← hv_eq, wordCounts_stutter, ← add_assoc, ← smul_add, mem_Hm]
      by_contra hndvd; rw [not_prime_dvd_multinomialCoeff_iff] at hndvd; have h0 := hndvd 0
      rw [sum_baseDigit_zero_nsmul_add _ _ hlt, monWeight_wordCounts, hb_len] at h0; exact h0.false
    obtain ⟨a, ha_eq⟩ := hrep
    exact ⟨v ++ [a], by simp [hv_len], by rw [stutter_append, stutter_cons,
      show stutter p [] = [] from rfl, List.append_nil, hv_eq, htake, ha_eq]⟩

/-- Contraction lemma (`lem:contraction`, L1052–1059): for every `u, z : I →₀ ℕ`,
`dpAvoidingCount (Hm I p) (p • z) (p • u) = dpAvoidingCount (Hm I p) z u` and
`primePathCount p (p • u) (p • z) = primePathCount p u z`. -/
theorem lem_contraction {p : ℕ} [Fact p.Prime] {I : Type*} (u z : I →₀ ℕ) :
    dpAvoidingCount (Hm I p) (p • z) (p • u) = dpAvoidingCount (Hm I p) z u ∧
    primePathCount p (p • u) (p • z) = primePathCount p u z := by
  classical
  have hp : p.Prime := Fact.out
  have hdp : dpAvoidingCount (Hm I p) (p • z) (p • u) = dpAvoidingCount (Hm I p) z u := by
    by_cases hle : u ≤ z
    · have hple : p • u ≤ p • z := fun i ↦ Nat.mul_le_mul_left p (hle i)
      have hsub : p • z - p • u = p • (z - u) := by
        ext i; simp [Finsupp.tsub_apply, Nat.mul_sub_left_distrib]
      have hst_av : ∀ {v : List I},
          (wordCounts v = z - u ∧ ∀ k < v.length, u + wordCounts (v.take k) ∉ Hm I p \ {z}) →
          (wordCounts (stutter p v) = p • z - p • u ∧
            ∀ t < (stutter p v).length,
              p • u + wordCounts ((stutter p v).take t) ∉ Hm I p \ {p • z}) := by
        rintro v ⟨hv_wc, hv_av⟩
        refine ⟨by rw [wordCounts_stutter, hv_wc, hsub], fun t ht ⟨htE, _⟩ ↦ ?_⟩
        rw [length_stutter] at ht
        rw [take_stutter_of_lt hp.pos v ht, wordCounts_append, wordCounts_stutter,
          wordCounts_replicate, ← add_assoc, ← smul_add] at htE
        have hk_lt : t / p < v.length := Nat.div_lt_of_lt_mul ht
        have hne_z : u + wordCounts (v.take (t / p)) ≠ z := fun heq ↦ by
          have h1 := congrArg monWeight heq; have h2 :=
            congrArg monWeight (add_tsub_cancel_of_le hle)
          rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le hk_lt.le] at h1
          rw [monWeight_add, ← hv_wc, monWeight_wordCounts] at h2; omega
        exact p_nsmul_add_notMem_Hm (fun hm ↦ hv_av (t / p) hk_lt ⟨hm, hne_z⟩)
          (by rw [monWeight_nsmul, monWeight_unitVec, mul_one]; exact Nat.mod_lt t hp.pos) htE
      have hst_surj : ∀ {w : List I},
          (wordCounts w = p • z - p • u ∧
            ∀ t < w.length, p • u + wordCounts (w.take t) ∉ Hm I p \ {p • z}) →
          ∃ v : List I,
            (wordCounts v = z - u ∧ ∀ k < v.length, u + wordCounts (v.take k) ∉ Hm I p \ {z}) ∧
            stutter p v = w := by
        rintro w ⟨hw_wc, hw_av⟩
        have hw_len : w.length = p * monWeight (z - u) := by
          rw [← monWeight_wordCounts w, hw_wc, hsub, monWeight_nsmul]
        rcases Nat.eq_zero_or_pos (monWeight (z - u)) with h0 | hpos
        · have hz0 : z - u = 0 := (monWeight_eq_zero_iff _).mp h0
          have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using hw_len)
          exact ⟨[], ⟨by simp [hz0], fun k hk ↦ by simp at hk⟩, by simp [stutter, hw0]⟩
        · set L := monWeight (z - u) - 1
          have hw_len' : w.length = (L + 1) * p := by
            rw [hw_len, show monWeight (z - u) =
              L + 1 from (Nat.sub_add_cancel hpos).symm, mul_comm]
          have hlt j (hj : j < L) : (j + 1) * p < w.length :=
            hw_len' ▸ Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hj) hp.pos
          have hne_pz {t : ℕ} (ht : t < w.length) : p • u + wordCounts (w.take t) ≠ p • z := by
            intro heq
            have h1 := congrArg monWeight heq
            have h2 := congrArg monWeight (add_tsub_cancel_of_le hple)
            rw [monWeight_add, monWeight_wordCounts, List.length_take_of_le ht.le] at h1
            rw [monWeight_add, ← hw_wc, monWeight_wordCounts] at h2; omega
          obtain ⟨v₀, _, hv₀_eq⟩ := exists_stutter_take_of_avoiding_shift u
            (hw_len' ▸ Nat.mul_le_mul_right p (Nat.le_succ L)) fun j hj hmem ↦
              hw_av ((j + 1) * p) (hlt j hj) ⟨hmem, hne_pz (hlt j hj)⟩
          set b := w.drop (L * p)
          have hb_len : b.length = p := by
            rw [List.length_drop, hw_len', Nat.succ_mul, Nat.add_sub_cancel_left]
          have hwc_add : p • wordCounts v₀ + wordCounts b = p • (z - u) := by
            rw [← wordCounts_stutter, hv₀_eq, ← wordCounts_append, List.take_append_drop, hw_wc,
              hsub]
          have hrep : ∃ a : I, b = List.replicate p a := by
            obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr fun hz ↦ hp.ne_zero (by
              have hwt := congrArg monWeight hz
              rw [monWeight_wordCounts, hb_len, monWeight_zero] at hwt; exact hwt)
            have hc := congrArg (fun f : I →₀ ℕ ↦ f a) hwc_add
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hc
            exact ⟨a, hb_len ▸ eq_replicate_of_wordCounts_ge (hb_len ▸ Nat.le_of_dvd
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
              ⟨(z - u) a - wordCounts v₀ a, by rw [Nat.mul_sub_left_distrib]; omega⟩)⟩
          obtain ⟨a, ha_eq⟩ := hrep; set v := v₀ ++ [a]
          have hst : stutter p v = w := by rw [stutter_append, stutter_cons,
            show stutter p [] =
              [] from rfl, List.append_nil, hv₀_eq, ← ha_eq, List.take_append_drop]
          have hv_wc : wordCounts v = z - u := by
            ext i; have hi := congrArg (fun f : I →₀ ℕ ↦ f i)
              (show p • wordCounts v = p • (z - u) by rw [← wordCounts_stutter, hst, hw_wc, hsub])
            simp only [Finsupp.smul_apply, smul_eq_mul] at hi
            exact Nat.eq_of_mul_eq_mul_left hp.pos hi
          refine ⟨v, ⟨hv_wc, fun k hk ⟨hkE, _⟩ ↦ ?_⟩, hst⟩
          have hkp : k * p < w.length := by
            rw [← hst, length_stutter,
              mul_comm p v.length]; exact Nat.mul_lt_mul_of_pos_right hk hp.pos
          refine hw_av (k * p) hkp ⟨?_, hne_pz hkp⟩
          rw [← hst, take_stutter_mul, wordCounts_stutter, ← smul_add,
            p_nsmul_mem_Hm_iff]; exact hkE
      rw [dpAvoidingCount_eq_card _ hple, dpAvoidingCount_eq_card _ hle]
      let f : {v : List I // wordCounts v = z - u ∧
            ∀ k < v.length, u + wordCounts (v.take k) ∉ Hm I p \ {z}} →
          {w : List I // wordCounts w = p • z - p • u ∧
            ∀ t < w.length, p • u + wordCounts (w.take t) ∉ Hm I p \ {p • z}} :=
        fun ⟨v, hv⟩ ↦ ⟨stutter p v, hst_av hv⟩
      exact (Nat.card_congr (Equiv.ofBijective f
        ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (stutter_injective hp.pos (congrArg Subtype.val h)),
         fun ⟨_, hw⟩ ↦ let ⟨v, hv, hst⟩ := hst_surj hw; ⟨⟨v, hv⟩, Subtype.ext hst⟩⟩)).symm
    · have hple : ¬ p • u ≤ p • z := fun h ↦ hle fun i ↦ by
        have := h i; simp only [Finsupp.smul_apply, smul_eq_mul] at this
        exact Nat.le_of_mul_le_mul_left this hp.pos
      rw [dpAvoidingCount_of_not_le _ hple, dpAvoidingCount_of_not_le _ hle]
  refine ⟨hdp, ?_⟩
  simp only [primePathCount_def, p_nsmul_mem_Hm_iff]; split_ifs <;> [exact hdp; rfl]

end LocalizationLemmas

end Papers.arxiv_2608_20234
