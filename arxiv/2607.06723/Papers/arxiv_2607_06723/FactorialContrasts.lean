module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_06723.ResponseInteraction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Factorial Finite-Difference Contrasts and Reduction Non-Commutativity

This module formalizes Corollary 1 and Appendix A.5 of *Optimization Geometrodynamics:
Variational Reduction and
Interaction Curvature* (`arXiv:2607.06723`), covering factorial finite-difference contrasts
$\delta_T f$, their $C^{|T|}$ integral representations on open neighborhoods of $[0, 1]^p$
and on smooth reduced energies $\bar{E}(y, \cdot)$, pairwise iterated-integral contrasts,
non-commutativity of reduction and finite differencing, and invariance under fiber-constant
perturbations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `Papers.arxiv_2607_06723`)

- Contrasts and mixed partials: `factorialContrast`, `factorialContrast_empty`,
  `factorialContrast_insert`, `factorialContrast_singleton`, `listPartial`, `mixedPartial`,
  `mixedPartial_empty`, `embedCube`.
- Integral representations: `factorialContrast_eq_integral`,
  `factorialContrast_eq_integral_univ`, `factorialContrast_reducedEnergy_eq`,
  `pairFactorialContrast_eq_integral`, `pairFactorialContrast_eq_integral_univ`.
- Reduction vs. differencing (Appendix A.5): `not_commute_reduction_factorialContrast`,
  `minimizerSection_eq_of_fiber_const`, `factorialContrast_eq_zero_of_fiber_const`.

## Source correspondence

In `sections/04_response_interaction.tex` and
`appendix/a_reduction_response.tex`:
- : `factorialContrast`, `factorialContrast_empty`,
  `factorialContrast_insert`, `factorialContrast_singleton`.
-  / : `mixedPartial`,
  `embedCube`, `factorialContrast_eq_integral`, `factorialContrast_eq_integral_univ`,
  `factorialContrast_reducedEnergy_eq`.
- : `pairFactorialContrast_eq_integral`,
  `pairFactorialContrast_eq_integral_univ`.
- : `not_commute_reduction_factorialContrast`,
  `minimizerSection_eq_of_fiber_const`, `factorialContrast_eq_zero_of_fiber_const`.
-/

public section

namespace Papers.arxiv_2607_06723

open Filter Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

/-- Factorial finite-difference contrast $\delta_T f = \sum_{B \subseteq T} (-1)^{|T| - |B|}
f(\mathbf{1}_B)$. -/
def factorialContrast {p : ℕ} (f : (Fin p → ℝ) → ℝ) (T : Finset (Fin p)) : ℝ :=
  ∑ B ∈ T.powerset, (-1 : ℝ) ^ (T.card - B.card) * f (fun i ↦ if i ∈ B then 1 else 0)

/-- Definitional equality for `factorialContrast`. -/
theorem factorialContrast_def {p : ℕ} (f : (Fin p → ℝ) → ℝ) (T : Finset (Fin p)) :
    factorialContrast f T =
      ∑ B ∈ T.powerset, (-1 : ℝ) ^ (T.card - B.card) * f (fun i ↦ if i ∈ B then 1 else 0) := by
  rfl

/-- Contrast over the empty index set evaluates to $f(0)$. -/
@[simp]
theorem factorialContrast_empty {p : ℕ} (f : (Fin p → ℝ) → ℝ) :
    factorialContrast f ∅ = f 0 := by simp [factorialContrast, Pi.zero_def]

/-- One-step difference recurrence: inserting $k \notin T$ applies $\mathsf{T}_k - I$ to
$\delta_T f$. -/
theorem factorialContrast_insert {p : ℕ} (f : (Fin p → ℝ) → ℝ) {k : Fin p} {T : Finset (Fin p)}
    (hk : k ∉ T) :
    factorialContrast f (insert k T) =
      factorialContrast (fun u ↦ f (Function.update u k 1)) T -
        factorialContrast (fun u ↦ f (Function.update u k 0)) T := by
  classical
  rw [factorialContrast, Finset.powerset_insert, Finset.sum_union]
  · have hcard : (insert k T).card = T.card + 1 := Finset.card_insert_of_notMem hk
    have h1 : ∑ B ∈ T.powerset, (-1 : ℝ) ^ ((insert k T).card - B.card) *
        f (fun i ↦ if i ∈ B then 1 else 0) =
        -factorialContrast (fun u ↦ f (Function.update u k 0)) T := by
      rw [factorialContrast, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hBk : k ∉ B := fun h ↦ hk (Finset.mem_powerset.mp hB h)
      have hle : B.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
      have hupd : (fun i ↦ if i ∈ B then (1 : ℝ) else 0) =
          Function.update (fun i ↦ if i ∈ B then 1 else 0) k 0 := by
        ext i; by_cases hik : i = k <;> simp [hik, hBk]
      rw [show (insert k T).card - B.card = (T.card - B.card) + 1 by omega, pow_succ, ← hupd]
      ring
    have h2 : ∑ B ∈ T.powerset.image (insert k), (-1 : ℝ) ^ ((insert k T).card - B.card) *
        f (fun i ↦ if i ∈ B then 1 else 0) =
        factorialContrast (fun u ↦ f (Function.update u k 1)) T := by
      rw [Finset.sum_image, factorialContrast]
      · refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBk : k ∉ B := fun h ↦ hk (Finset.mem_powerset.mp hB h)
        have hBcard : (insert k B).card = B.card + 1 := Finset.card_insert_of_notMem hBk
        have hupd : (fun i ↦ if i ∈ insert k B then (1 : ℝ) else 0) =
            Function.update (fun i ↦ if i ∈ B then 1 else 0) k 1 := by
          ext i; by_cases hik : i = k <;> simp [hik]
        rw [show (insert k T).card - (insert k B).card = T.card - B.card by omega, hupd]
      · intro B₁ hB₁ B₂ hB₂ heq; ext x; by_cases hxk : x = k
        · subst hxk
          simp [show x ∉ B₁ from fun h ↦ hk (Finset.mem_powerset.mp hB₁ h),
            show x ∉ B₂ from fun h ↦ hk (Finset.mem_powerset.mp hB₂ h)]
        · simpa [hxk] using Finset.ext_iff.mp heq x
    rw [h1, h2]; ring
  · rw [Finset.disjoint_left]; intro B hB1 hB2
    rcases Finset.mem_image.mp hB2 with ⟨B', _, rfl⟩
    exact hk (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self k B'))

/-- Singleton factorial contrast $\delta_{\{i\}} f = f(e_i) - f(0)$. -/
theorem factorialContrast_singleton {p : ℕ} (f : (Fin p → ℝ) → ℝ) (i : Fin p) :
    factorialContrast f {i} = f (Pi.single i 1) - f 0 := by
  have hpow : ({i} : Finset (Fin p)).powerset = {∅, {i}} := by
    ext B; simp [Finset.subset_singleton_iff]
  rw [factorialContrast, hpow, Finset.sum_pair (by simp)]
  simp only [Finset.card_singleton, Finset.card_empty, tsub_zero, pow_one, neg_one_mul, tsub_self,
    pow_zero, one_mul, Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton]
  have h1 : (fun j : Fin p ↦ if j = i then (1 : ℝ) else 0) = Pi.single i 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  rw [show (fun _ : Fin p ↦ (0 : ℝ)) = 0 from rfl, h1]; ring

/-- Iterated partial derivative along a list of coordinate indices. -/
def listPartial {p : ℕ} : List (Fin p) → ((Fin p → ℝ) → ℝ) → (Fin p → ℝ) → ℝ
  | [], f, u => f u
  | i :: L, f, u => fderiv ℝ (listPartial L f) u (Pi.single i 1)

/-- Canonical mixed partial derivative $\partial_T^{|T|} f(u)$ obtained by differentiating along the
sorted coordinates of $T$. -/
def mixedPartial {p : ℕ} (T : Finset (Fin p)) (f : (Fin p → ℝ) → ℝ) (u : Fin p → ℝ) : ℝ :=
  listPartial (T.sort (· ≤ ·)) f u

/-- Definitional equality for `mixedPartial`. -/
theorem mixedPartial_def {p : ℕ} (T : Finset (Fin p)) (f : (Fin p → ℝ) → ℝ) (u : Fin p → ℝ) :
    mixedPartial T f u = listPartial (T.sort (· ≤ ·)) f u := by rfl

/-- Mixed partial over the empty index set is evaluation of $f$. -/
@[simp]
theorem mixedPartial_empty {p : ℕ} (f : (Fin p → ℝ) → ℝ) (u : Fin p → ℝ) :
    mixedPartial ∅ f u = f u := by simp [mixedPartial, listPartial]

private lemma contDiffOn_listPartial {p : ℕ} (L : List (Fin p)) {S : Set (Fin p → ℝ)}
    (hS : IsOpen S) {f : (Fin p → ℝ) → ℝ} {k : ℕ} (hk : L.length ≤ k)
    (hf : ContDiffOn ℝ (k : ℕ) f S) :
    ContDiffOn ℝ ((k - L.length : ℕ)) (listPartial L f) S := by
  induction L generalizing k with
  | nil => simpa [listPartial] using hf
  | cons i L ih =>
    simp only [List.length_cons] at hk ⊢
    have ih' := ih (by omega : L.length ≤ k) hf
    rw [show ((k - L.length : ℕ) : WithTop ℕ∞) = ((k - (L.length + 1) : ℕ) : WithTop ℕ∞) + 1 by
      exact_mod_cast (by omega : k - L.length = (k - (L.length + 1)) + 1)] at ih'
    intro u hu
    exact (((ih'.contDiffAt (hS.mem_nhds hu)).fderiv_right le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt

private lemma listPartial_permOn {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {L₁ L₂ : List (Fin p)} (hperm : L₁.Perm L₂) {f : (Fin p → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (L₁.length : ℕ) f S) :
    Set.EqOn (listPartial L₁ f) (listPartial L₂ f) S := by
  induction hperm with
  | nil => intro _ _; rfl
  | @cons i L₁ L₂ _ ih =>
    simp only [List.length_cons] at hf
    have hEq := ih (hf.of_le (by exact_mod_cast Nat.le_succ _))
    intro u hu
    have hev : listPartial L₁ f =ᶠ[𝓝 u] listPartial L₂ f :=
      Filter.eventually_of_mem (hS.mem_nhds hu) fun _ hx ↦ hEq hx
    simp only [listPartial, hev.fderiv_eq]
  | @swap j i L =>
    simp only [List.length_cons] at hf
    have hL : ContDiffOn ℝ (2 : ℕ) (listPartial L f) S := by
      have h := contDiffOn_listPartial L hS (by omega : L.length ≤ L.length + 1 + 1) hf
      rwa [show L.length + 1 + 1 - L.length = 2 by omega] at h
    intro u hu
    simp only [listPartial]
    have hLu : ContDiffAt ℝ (2 : ℕ) (listPartial L f) u := hL.contDiffAt (hS.mem_nhds hu)
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (listPartial L f)) u :=
      (hLu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hfv : ∀ v : Fin p → ℝ, fderiv ℝ (fun x ↦ fderiv ℝ (listPartial L f) x v) u =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (listPartial L f)) u) :=
      fun v ↦ by simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp u hd2.hasFDerivAt).fderiv
    rw [hfv (Pi.single i 1), hfv (Pi.single j 1)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact hLu.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)
  | @trans _ _ _ h12 _ ih1 ih2 =>
    exact (ih1 hf).trans (ih2 (h12.length_eq ▸ hf))

private lemma continuous_update_const {p : ℕ} (k : Fin p) (c : ℝ) :
    Continuous (fun u : Fin p → ℝ ↦ Function.update u k c) :=
  continuous_pi fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa using continuous_const
    · simp only [Function.update_of_ne hik]; exact continuous_apply i

private lemma contDiff_update_const_map {p : ℕ} (k : Fin p) (c : ℝ) (m : ℕ) :
    ContDiff ℝ (m : ℕ) (fun u : Fin p → ℝ ↦ Function.update u k c) :=
  contDiff_pi.mpr fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa using contDiff_const
    · simp [Function.update_of_ne hik, contDiff_apply]

private lemma listPartial_comp_updateOn {p : ℕ} (L : List (Fin p)) {S : Set (Fin p → ℝ)}
    (hS : IsOpen S) {k : Fin p} (hk : k ∉ L) (c : ℝ) {f : (Fin p → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (L.length : ℕ) f S) {u : Fin p → ℝ}
    (hu : Function.update u k c ∈ S) :
    listPartial L (fun x ↦ f (Function.update x k c)) u =
      listPartial L f (Function.update u k c) := by
  induction L generalizing u with
  | nil => rfl
  | cons i L ih =>
    simp only [List.mem_cons, not_or, List.length_cons] at hk hf
    have hS_pre : IsOpen {x : Fin p → ℝ | Function.update x k c ∈ S} :=
      hS.preimage (continuous_update_const k c)
    have hev : listPartial L (fun x ↦ f (Function.update x k c)) =ᶠ[𝓝 u]
        fun x ↦ listPartial L f (Function.update x k c) :=
      Filter.eventually_of_mem (hS_pre.mem_nhds hu) fun _ hx ↦
        ih hk.2 (hf.of_le (by exact_mod_cast Nat.le_succ _)) hx
    simp only [listPartial, hev.fderiv_eq]
    have hL_cd : ContDiffOn ℝ (1 : ℕ) (listPartial L f) S := by
      have h := contDiffOn_listPartial L hS (by omega : L.length ≤ L.length + 1) hf
      rwa [show L.length + 1 - L.length = 1 by omega] at h
    have hL_diff : DifferentiableAt ℝ (listPartial L f) (Function.update u k c) :=
      (hL_cd.contDiffAt (hS.mem_nhds hu)).differentiableAt (by simp)
    have hupd_deriv : HasFDerivAt (fun x : Fin p → ℝ ↦ Function.update x k c)
        (ContinuousLinearMap.id ℝ (Fin p → ℝ) -
          (ContinuousLinearMap.proj k).smulRight (Pi.single k 1)) u := by
      have hpi : HasFDerivAt (fun x : Fin p → ℝ ↦ Function.update x k c)
          (ContinuousLinearMap.pi fun j ↦ if j = k then 0
            else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) u := by
        refine hasFDerivAt_pi.mpr fun j ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self, ↓reduceIte]; exact hasFDerivAt_const c u
        · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt
      refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_)
      by_cases hjk : j = k <;> simp [hjk]
    change fderiv ℝ (listPartial L f ∘ fun x ↦ Function.update x k c) u (Pi.single i 1) = _
    rw [(hL_diff.hasFDerivAt.comp u hupd_deriv).fderiv]; simp [hk.1]

private lemma mixedPartial_insertOn {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {k : Fin p} {T : Finset (Fin p)} (hk : k ∉ T) {f : (Fin p → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ((T.card + 1 : ℕ)) f S) {u : Fin p → ℝ} (hu : u ∈ S) :
    mixedPartial (insert k T) f u = fderiv ℝ (mixedPartial T f) u (Pi.single k 1) := by
  have hperm : ((insert k T).sort (· ≤ ·)).Perm (k :: T.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_cons.mpr ⟨by simp [hk], Finset.sort_nodup _ _⟩)]
    intro x; simp [Finset.mem_sort, Finset.mem_insert]
  rw [mixedPartial, listPartial_permOn hS hperm
    (by rw [Finset.length_sort, Finset.card_insert_of_notMem hk]; exact hf) hu]
  rfl

/-- Embedding of the $T$-indexed unit cube $[0, 1]^T$ into $[0, 1]^p$ as $(u_T, 0_{T^c})$. -/
def embedCube {p : ℕ} (T : Finset (Fin p)) (x : T → ℝ) : Fin p → ℝ :=
  fun i ↦ if hi : i ∈ T then x ⟨i, hi⟩ else 0

/-- Definitional equality for `embedCube`. -/
theorem embedCube_def {p : ℕ} (T : Finset (Fin p)) (x : T → ℝ) :
    embedCube T x = fun i ↦ if hi : i ∈ T then x ⟨i, hi⟩ else 0 := by rfl

private lemma continuous_embedCube {p : ℕ} (T : Finset (Fin p)) : Continuous (embedCube T) :=
  continuous_pi fun i ↦ by
    by_cases hi : i ∈ T <;> simp [embedCube, hi, continuous_apply, continuous_const]

private lemma embedCube_mem_Icc {p : ℕ} (T : Finset (Fin p)) {x : T → ℝ}
    (hx : x ∈ Set.Icc (0 : T → ℝ) 1) (i : Fin p) :
    embedCube T x i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ T
  · simpa [embedCube, hi] using ⟨hx.1 ⟨i, hi⟩, hx.2 ⟨i, hi⟩⟩
  · simp [embedCube, hi]

private lemma update_embedCube_mem_Icc {p : ℕ} (T : Finset (Fin p)) (k : Fin p)
    {x : T → ℝ} (hx : x ∈ Set.Icc (0 : T → ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin p) :
    Function.update (embedCube T x) k t i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hik : i = k
  · subst hik; simpa using ht
  · simp only [Function.update_of_ne hik]; exact embedCube_mem_Icc T hx i

private lemma continuousOn_fderiv_update {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {g : (Fin p → ℝ) → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g S) (u : Fin p → ℝ) (k v : Fin p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.update u k t ∈ S) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (Function.update u k t) (Pi.single v 1))
      (Set.Icc 0 1) := by
  have hline : Continuous (fun s : ℝ ↦ Function.update u k s) := continuous_pi fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; exact continuous_id
    · simp [Function.update_of_ne hik, continuous_const]
  exact fun t ht ↦ (((hg.contDiffAt (hS.mem_nhds (hseg t ht))).continuousAt_fderiv
    (by simp)).comp hline.continuousAt |>.clm_apply continuousAt_const).continuousWithinAt

private lemma intervalIntegral_fderiv_single_on {p : ℕ} {S : Set (Fin p → ℝ)} (hS : IsOpen S)
    {g : (Fin p → ℝ) → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g S) (u : Fin p → ℝ) (k : Fin p)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.update u k t ∈ S) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ g (Function.update u k t) (Pi.single k 1)) =
      g (Function.update u k 1) - g (Function.update u k 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ g (Function.update u k s)) (fun t ht ↦ ?_)
    ((continuousOn_fderiv_update hS hg u k k hseg).intervalIntegrable_of_Icc zero_le_one)
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update u k s) (Pi.single k 1) t := by
    have hpi : HasFDerivAt (fun s : ℝ ↦ Function.update u k s)
        (ContinuousLinearMap.pi fun i ↦ if i = k then ContinuousLinearMap.id ℝ ℝ else 0) t :=
      hasFDerivAt_pi.mpr fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp only [Function.update_self]
          exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
        · simp only [Function.update_of_ne hik, hik, ↓reduceIte]; exact hasFDerivAt_const (u i) t
    convert hpi.hasDerivAt using 1; ext i; by_cases hik : i = k <;> simp [hik]
  exact ((hg.contDiffAt (hS.mem_nhds (hseg t ht))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hupd

/-- Integral representation of factorial contrasts: if $f$ is $C^{|T|}$ on an open neighborhood
$S \supseteq
[0, 1]^p$, then $\delta_T f = \int_{[0, 1]^T} \partial_T^{|T|} f(u_T, 0_{T^c})\,du_T$. -/
theorem factorialContrast_eq_integral {p : ℕ} (T : Finset (Fin p))
    {S : Set (Fin p → ℝ)} {f : (Fin p → ℝ) → ℝ} (hS_open : IsOpen S)
    (hS_cube : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) → u ∈ S)
    (hf : ContDiffOn ℝ (T.card : ℕ) f S) :
    factorialContrast f T =
      ∫ x in Set.Icc (0 : T → ℝ) 1, mixedPartial T f (embedCube T x) := by
  induction T using Finset.induction_on generalizing S f with
  | empty =>
    rw [factorialContrast_empty]
    have huniv : Set.Icc (0 : (∅ : Finset (Fin p)) → ℝ) 1 = Set.univ := by
      ext x; simp [Subsingleton.elim x 0]
    rw [huniv, setIntegral_univ, Measure.volume_pi_eq_dirac 0, integral_dirac, mixedPartial_empty]
    congr 1
  | @insert k T hk ih =>
    have hf' : ContDiffOn ℝ ((T.card + 1 : ℕ)) f S := Finset.card_insert_of_notMem hk ▸ hf
    have hfT : ContDiffOn ℝ (T.card : ℕ) f S := hf'.of_le (by exact_mod_cast Nat.le_succ T.card)
    rw [factorialContrast_insert f hk]
    have hmp_eq :
        (∫ y in Set.Icc (0 : ↥(insert k T) → ℝ) 1,
            mixedPartial (insert k T) f (embedCube (insert k T) y)) =
          ∫ y in Set.Icc (0 : ↥(insert k T) → ℝ) 1,
            fderiv ℝ (mixedPartial T f) (embedCube (insert k T) y) (Pi.single k 1) :=
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦
        mixedPartial_insertOn hS_open hk hf' (hS_cube _ (embedCube_mem_Icc (insert k T) hy))
    rw [hmp_eq]
    let q : ↥(insert k T) → Prop := fun i ↦ i.1 = k
    let instU : Unique {i : ↥(insert k T) // q i} :=
      { default := ⟨⟨k, Finset.mem_insert_self k T⟩, rfl⟩
        uniq := fun ⟨⟨i, hi⟩, hqi⟩ ↦ Subtype.ext (Subtype.ext hqi) }
    let e_not : {i : ↥(insert k T) // ¬ q i} ≃ T :=
      { toFun := fun ⟨⟨i, hi⟩, hqi⟩ ↦ ⟨i, (Finset.mem_insert.mp hi).resolve_left hqi⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_insert_of_mem hi⟩, fun h ↦ hk (h ▸ hi)⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    let e_prod : (↥(insert k T) → ℝ) ≃ᵐ ℝ × (T → ℝ) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert k T) ↦ ℝ) q).trans
        ((@MeasurableEquiv.funUnique {i : ↥(insert k T) // q i} ℝ instU).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ : T ↦ ℝ) e_not))
    have hmp_split : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert k T) ↦ ℝ) q)
        volume (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using
        volume_preserving_piEquivPiSubtypeProd (fun _ : ↥(insert k T) ↦ ℝ) q
    have hmp_u : MeasurePreserving
        (@MeasurableEquiv.funUnique {i : ↥(insert k T) // q i} ℝ instU _)
        (@volume ({i : ↥(insert k T) // q i} → ℝ)
          (@MeasureSpace.pi _ (Subtype.fintype q) _ _)) volume := by
      rw [Subsingleton.elim (Subtype.fintype q) (@Unique.fintype _ instU)]
      exact @volume_preserving_funUnique {i : ↥(insert k T) // q i} ℝ instU _
    have hmp_prod : MeasurePreserving e_prod volume (volume.prod volume) :=
      (hmp_u.prod (volume_measurePreserving_piCongrLeft (fun _ : T ↦ ℝ) e_not)).comp hmp_split
    have he_prod_apply : ∀ y : ↥(insert k T) → ℝ, e_prod y =
        (y ⟨k, Finset.mem_insert_self k T⟩, fun z : T ↦ y ⟨z.1, Finset.mem_insert_of_mem z.2⟩) :=
      fun _ ↦ rfl
    have hpre : e_prod ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : T → ℝ) 1) =
        Set.Icc (0 : ↥(insert k T) → ℝ) 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
        Pi.one_apply, he_prod_apply]
      refine ⟨fun ⟨⟨ht0, ht1⟩, hx0, hx1⟩ ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩,
        fun ⟨hy0, hy1⟩ ↦ ⟨⟨hy0 _, hy1 _⟩, fun ⟨i, hi⟩ ↦ hy0 _, fun ⟨i, hi⟩ ↦ hy1 _⟩⟩
      · by_cases hik : i = k
        · subst hik; exact ht0
        · exact hx0 ⟨i, (Finset.mem_insert.mp hi).resolve_left hik⟩
      · by_cases hik : i = k
        · subst hik; exact ht1
        · exact hx1 ⟨i, (Finset.mem_insert.mp hi).resolve_left hik⟩
    have hsymm_embed : ∀ (t : ℝ) (x : T → ℝ),
        embedCube (insert k T) (e_prod.symm (t, x)) = Function.update (embedCube T x) k t := by
      intro t x
      have hpair := (he_prod_apply (e_prod.symm (t, x))).symm.trans (e_prod.apply_symm_apply (t, x))
      have h1 : (e_prod.symm (t, x)) ⟨k, Finset.mem_insert_self k T⟩ = t := congr_arg Prod.fst hpair
      have h2 : ∀ z : T, (e_prod.symm (t, x)) ⟨z.1, Finset.mem_insert_of_mem z.2⟩ = x z :=
        fun z ↦ congr_fun (congr_arg Prod.snd hpair) z
      ext i; by_cases hik : i = k
      · subst hik; simp [embedCube, h1]
      · simp only [Function.update_of_ne hik, embedCube]; by_cases hiT : i ∈ T
        · simp [Finset.mem_insert_of_mem hiT, hiT, h2 ⟨i, hiT⟩]
        · simp [hik, hiT]
    have hmp_cd1 : ContDiffOn ℝ (1 : ℕ) (mixedPartial T f) S := by
      have h := contDiffOn_listPartial (T.sort (· ≤ ·)) hS_open
        (by rw [Finset.length_sort]; omega : (T.sort (· ≤ ·)).length ≤ T.card + 1) hf'
      rwa [show T.card + 1 - (T.sort (· ≤ ·)).length = 1 by rw [Finset.length_sort]; omega] at h
    have hemb_cont : ∀ c : ℝ, Continuous (fun x : T → ℝ ↦ Function.update (embedCube T x) k c) :=
      fun c ↦ continuous_pi fun i ↦ by
        by_cases hik : i = k
        · subst hik; simpa using continuous_const
        · simp_rw [Function.update_of_ne hik]
          exact (continuous_apply i).comp (continuous_embedCube T)
    let gk : ℝ × (T → ℝ) → ℝ := fun p ↦
      fderiv ℝ (mixedPartial T f) (Function.update (embedCube T p.2) k p.1) (Pi.single k 1)
    have hcont_g : ContinuousOn gk (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : T → ℝ) 1) := by
      have hpair : Continuous (fun p : ℝ × (T → ℝ) ↦ Function.update (embedCube T p.2) k p.1) :=
        continuous_pi fun i ↦ by
          by_cases hik : i = k
          · subst hik; simpa using continuous_fst
          · simp_rw [Function.update_of_ne hik]
            exact (continuous_apply i).comp ((continuous_embedCube T).comp continuous_snd)
      intro p hp
      have hpS : Function.update (embedCube T p.2) k p.1 ∈ S :=
        hS_cube _ (update_embedCube_mem_Icc T k hp.2 hp.1)
      have hfd : ContinuousAt (fun q : ℝ × (T → ℝ) ↦
          fderiv ℝ (mixedPartial T f) (Function.update (embedCube T q.2) k q.1)) p :=
        ((hmp_cd1.contDiffAt (hS_open.mem_nhds hpS)).continuousAt_fderiv (by simp)).comp
          (f := fun q : ℝ × (T → ℝ) ↦ Function.update (embedCube T q.2) k q.1)
          hpair.continuousAt
      exact (hfd.clm_apply continuousAt_const).continuousWithinAt
    have hint_prod : IntegrableOn gk (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : T → ℝ) 1)
        (volume.prod volume) :=
      hcont_g.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hchange : ∫ y in Set.Icc (0 : ↥(insert k T) → ℝ) 1,
          fderiv ℝ (mixedPartial T f) (embedCube (insert k T) y) (Pi.single k 1) =
        ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : T → ℝ) 1, gk p ∂(volume.prod volume) := by
      rw [← hpre, ← hmp_prod.setIntegral_preimage_emb e_prod.measurableEmbedding _
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : T → ℝ) 1)]
      refine setIntegral_congr_fun (e_prod.measurable (measurableSet_Icc.prod measurableSet_Icc))
        fun y _ ↦ ?_
      simp only [gk, ← hsymm_embed (e_prod y).1 (e_prod y).2, e_prod.symm_apply_apply]
    rw [hchange]; simp only [← Measure.prod_restrict, IntegrableOn] at hint_prod ⊢
    rw [integral_prod_symm _ hint_prod]
    have hftc : ∀ x ∈ Set.Icc (0 : T → ℝ) 1, (∫ t in Set.Icc (0 : ℝ) 1, gk (t, x)) =
        mixedPartial T f (Function.update (embedCube T x) k 1) -
          mixedPartial T f (Function.update (embedCube T x) k 0) := fun x hx ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral_fderiv_single_on hS_open hmp_cd1 (embedCube T x) k
        fun t ht ↦ hS_cube _ (update_embedCube_mem_Icc T k hx ht)
    rw [setIntegral_congr_fun measurableSet_Icc hftc]
    have hint1 : IntegrableOn
        (fun x : T → ℝ ↦ mixedPartial T f (Function.update (embedCube T x) k 1))
        (Set.Icc (0 : T → ℝ) 1) :=
      (hmp_cd1.continuousOn.comp (hemb_cont 1).continuousOn fun x hx ↦
        hS_cube _ (update_embedCube_mem_Icc T k hx ⟨zero_le_one, le_rfl⟩)).integrableOn_compact
        isCompact_Icc
    have hint0 : IntegrableOn
        (fun x : T → ℝ ↦ mixedPartial T f (Function.update (embedCube T x) k 0))
        (Set.Icc (0 : T → ℝ) 1) :=
      (hmp_cd1.continuousOn.comp (hemb_cont 0).continuousOn fun x hx ↦
        hS_cube _ (update_embedCube_mem_Icc T k hx ⟨le_rfl, zero_le_one⟩)).integrableOn_compact
        isCompact_Icc
    have hS_upd : ∀ c ∈ Set.Icc (0 : ℝ) 1,
        IsOpen {u : Fin p → ℝ | Function.update u k c ∈ S} ∧
        (∀ u : Fin p → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) → Function.update u k c ∈ S) ∧
        ContDiffOn ℝ (T.card : ℕ) (fun u ↦ f (Function.update u k c))
          {u : Fin p → ℝ | Function.update u k c ∈ S} := fun c hc ↦
      ⟨hS_open.preimage (continuous_update_const k c),
        fun u hu ↦ hS_cube _ fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simpa using hc
          · simp [Function.update_of_ne hjk, hu j],
        hfT.comp (contDiff_update_const_map k c T.card).contDiffOn fun _ hu ↦ hu⟩
    obtain ⟨hS1_open, hS1_cube, hS1_cd⟩ := hS_upd 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hS0_open, hS0_cube, hS0_cd⟩ := hS_upd 0 ⟨le_rfl, zero_le_one⟩
    rw [integral_sub hint1 hint0, ih hS1_open hS1_cube hS1_cd, ih hS0_open hS0_cube hS0_cd]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      listPartial_comp_updateOn (T.sort (· ≤ ·)) hS_open (by simp [Finset.mem_sort, hk]) _
        (by rw [Finset.length_sort]; exact hfT)
        (hS_cube _ (update_embedCube_mem_Icc T k hx (by norm_num)))

/-- Global $C^{|T|}$ integral representation of factorial contrasts. -/
theorem factorialContrast_eq_integral_univ {p : ℕ} (T : Finset (Fin p))
    {f : (Fin p → ℝ) → ℝ} (hf : ContDiff ℝ (T.card : ℕ) f) :
    factorialContrast f T =
      ∫ x in Set.Icc (0 : T → ℝ) 1, mixedPartial T f (embedCube T x) :=
  factorialContrast_eq_integral T isOpen_univ (fun _ _ ↦ Set.mem_univ _) hf.contDiffOn

/-- Specialization of  to the
reduced energy $\bar{E}(y, \cdot)$ under `SmoothStableReduction` when $\{y\} \times [0, 1]^p
\subseteq U$ and $|T| \le r$. -/
theorem factorialContrast_reducedEnergy_eq {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
    [NormedAddCommGroup E_H] [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H]
    {p : ℕ} {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r) {y : E_Y}
    (hy_cube : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) →
      (y, WithLp.toLp 2 u) ∈ U)
    {T : Finset (Fin p)} (hT : T.card ≤ r) :
    factorialContrast (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) T =
      ∫ x in Set.Icc (0 : T → ℝ) 1,
        mixedPartial T (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u))
          (embedCube T x) := by
  let toLpCLM : (Fin p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hmap_cd : ContDiff ℝ (T.card : ℕ) (fun u : Fin p → ℝ ↦ (y, toLpCLM u)) :=
    contDiff_const.prodMk toLpCLM.contDiff
  have hf_cd : ContDiffOn ℝ (T.card : ℕ)
      (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u))
      {u : Fin p → ℝ | (y, WithLp.toLp 2 u) ∈ U} :=
    ((contDiffOn_reducedEnergy hred).of_le (by exact_mod_cast hT)).comp
      hmap_cd.contDiffOn fun _ hu ↦ hu
  exact factorialContrast_eq_integral T (hred.isOpen_U.preimage hmap_cd.continuous)
    hy_cube hf_cd

private lemma update_pair_mem_Icc {p : ℕ} (i j : Fin p) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (k : Fin p) :
    Function.update (Function.update (0 : Fin p → ℝ) i a) j b k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hkj : k = j
  · subst hkj; simpa using hb
  · by_cases hki : k = i
    · subst hki; simpa [hkj] using ha
    · simp [hkj, hki]

/-- Pairwise factorial contrast as an iterated integral of the mixed second derivative
$\partial^2_{u_i u_j} f$: if $f$ is $C^2$ on an open
neighborhood $S \supseteq [0, 1]^p$ and $i \ne j$, then $\delta_{\{i, j\}} f = \int_0^1 \int_0^1
\partial^2_{u_i u_j} f(u_i e_i + u_j e_j)\,du_j\,du_i$. -/
theorem pairFactorialContrast_eq_integral {p : ℕ} {S : Set (Fin p → ℝ)}
    {f : (Fin p → ℝ) → ℝ} (hS_open : IsOpen S)
    (hS_cube : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) → u ∈ S)
    (hf : ContDiffOn ℝ (2 : ℕ) f S) {i j : Fin p} (hij : i ≠ j) :
    factorialContrast f {i, j} =
      ∫ u_i in (0 : ℝ)..1, ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1))
          (Function.update (Function.update 0 i u_i) j u_j) (Pi.single i 1) := by
  let upd : ℝ → ℝ → (Fin p → ℝ) := fun a b ↦ Function.update (Function.update 0 i a) j b
  have hcube : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, upd a b ∈ S :=
    fun _ ha _ hb ↦ hS_cube _ (update_pair_mem_Icc i j ha hb)
  have hfi_cd : ContDiffOn ℝ (1 : ℕ) (fun w ↦ fderiv ℝ f w (Pi.single i 1)) S := fun w hw ↦
    ((hf.contDiffAt (hS_open.mem_nhds hw)).fderiv_right le_rfl).clm_apply
      contDiffAt_const |>.contDiffWithinAt
  have hinner : ∀ u_i ∈ Set.uIcc (0 : ℝ) 1,
      (∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1)) (upd u_i u_j) (Pi.single i 1)) =
      fderiv ℝ f (upd u_i 1) (Pi.single i 1) - fderiv ℝ f (upd u_i 0) (Pi.single i 1) := by
    intro u_i hu_i
    rw [Set.uIcc_of_le zero_le_one] at hu_i
    have hswap : ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1)) (upd u_i u_j) (Pi.single i 1) =
        ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single i 1)) (upd u_i u_j) (Pi.single j 1) := by
      refine intervalIntegral.integral_congr fun u_j hu_j ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu_j
      have hw2 : ContDiffAt ℝ (2 : ℕ) f (upd u_i u_j) :=
        hf.contDiffAt (hS_open.mem_nhds (hcube u_i hu_i u_j hu_j))
      have hd2 : DifferentiableAt ℝ (fderiv ℝ f) (upd u_i u_j) :=
        (hw2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hfd : ∀ a b : Fin p → ℝ, fderiv ℝ (fun w ↦ fderiv ℝ f w a) (upd u_i u_j) b =
          fderiv ℝ (fderiv ℝ f) (upd u_i u_j) b a := fun a b ↦ by
        simpa [Function.comp_def] using DFunLike.congr_fun
          ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp
            (upd u_i u_j) hd2.hasFDerivAt).fderiv b
      rw [hfd (Pi.single j 1) (Pi.single i 1), hfd (Pi.single i 1) (Pi.single j 1)]
      exact hw2.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)
    rw [hswap]
    exact intervalIntegral_fderiv_single_on hS_open hfi_cd (Function.update 0 i u_i) j
      (hcube u_i hu_i)
  have hrew : ∀ c : ℝ, (fun u_i ↦ fderiv ℝ f (upd u_i c) (Pi.single i 1)) =
      fun u_i ↦ fderiv ℝ f (Function.update (Function.update 0 j c) i u_i) (Pi.single i 1) :=
    fun c ↦ funext fun u_i ↦ by dsimp only [upd]; rw [Function.update_comm hij]
  have hint : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun u_i ↦ fderiv ℝ f (upd u_i c) (Pi.single i 1)) volume 0 1 :=
    fun c hc ↦ by
      rw [hrew c]
      refine (continuousOn_fderiv_update hS_open (hf.of_le (by norm_num))
        (Function.update 0 j c) i i fun t ht ↦ ?_).intervalIntegrable_of_Icc zero_le_one
      rw [← Function.update_comm hij]; exact hcube t ht c hc
  have houter : ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ u_i in (0 : ℝ)..1, fderiv ℝ f (upd u_i c) (Pi.single i 1)) =
        f (upd 1 c) - f (upd 0 c) := fun c hc ↦ by
    rw [hrew c, intervalIntegral_fderiv_single_on hS_open (hf.of_le (by norm_num))
      (Function.update 0 j c) i fun t ht ↦ by
        rw [← Function.update_comm hij]; exact hcube t ht c hc]
    dsimp only [upd]; rw [Function.update_comm hij, Function.update_comm hij]
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub (hint 1 ⟨zero_le_one, le_rfl⟩) (hint 0 ⟨le_rfl, zero_le_one⟩),
    houter 1 ⟨zero_le_one, le_rfl⟩, houter 0 ⟨le_rfl, zero_le_one⟩,
    show ({i, j} : Finset (Fin p)) = insert i {j} from rfl,
    factorialContrast_insert f (Finset.notMem_singleton.mpr hij),
    factorialContrast_singleton, factorialContrast_singleton]
  have h11 : Function.update (Pi.single j (1 : ℝ)) i 1 = upd 1 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h10 : Function.update (0 : Fin p → ℝ) i 1 = upd 1 0 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h01 : Function.update (Pi.single j (1 : ℝ)) i 0 = upd 0 1 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj, hij, hij.symm]
  have h00 : Function.update (0 : Fin p → ℝ) i 0 = upd 0 0 := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [upd, hki, hkj]
  rw [h11, h10, h01, h00]; ring

/-- Global $C^2$ pairwise factorial contrast. -/
theorem pairFactorialContrast_eq_integral_univ {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : ContDiff ℝ (2 : ℕ) f) {i j : Fin p} (hij : i ≠ j) :
    factorialContrast f {i, j} =
      ∫ u_i in (0 : ℝ)..1, ∫ u_j in (0 : ℝ)..1,
        fderiv ℝ (fun v ↦ fderiv ℝ f v (Pi.single j 1))
          (Function.update (Function.update 0 i u_i) j u_j) (Pi.single i 1) :=
  pairFactorialContrast_eq_integral isOpen_univ (fun _ _ ↦ Set.mem_univ _) hf.contDiffOn hij

/-- Appendix A.5 counterexample: reduction need not commute with finite differencing. For
$E_0(\sigma) = \sigma^2$ and $E_1(\sigma) = (\sigma - 1)^2$, both reduced minima vanish, whereas
$E_1 - E_0$ is unbounded below. -/
theorem not_commute_reduction_factorialContrast :
    sInf (Set.range fun σ : ℝ ↦ (σ - 1) ^ 2) - sInf (Set.range fun σ : ℝ ↦ σ ^ 2) = 0 ∧
      ¬ BddBelow (Set.range fun σ : ℝ ↦ (σ - 1) ^ 2 - σ ^ 2) := by
  have hsInf : ∀ c : ℝ, sInf (Set.range fun σ : ℝ ↦ (σ - c) ^ 2) = 0 := fun c ↦
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; positivity⟩ ⟨c, by dsimp; ring⟩)
      (le_csInf ⟨0, ⟨c, by dsimp; ring⟩⟩ fun y hy ↦ by rcases hy with ⟨σ, rfl⟩; positivity)
  refine ⟨by simpa using congr_arg₂ (· - ·) (hsInf 1) (hsInf 0), ?_⟩
  rintro ⟨M, hM⟩; have hval := hM ⟨max 1 (1 - M), rfl⟩; simp only at hval
  have h1 : (max 1 (1 - M) - 1) ^ 2 - (max 1 (1 - M)) ^ 2 = 1 - 2 * max 1 (1 - M) := by ring
  rw [h1] at hval; linarith [le_max_left (1 : ℝ) (1 - M), le_max_right (1 : ℝ) (1 - M)]

/-- Appendix A.5 (minimizer invariance): if each $\Delta_i(y, \sigma) = c_i(y)$ is constant in
$\sigma$ on $\{y\} \times U_y \times V$, then $\sigma_\star(y, \cdot)$ is constant on the fiber. -/
theorem minimizerSection_eq_of_fiber_const {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [NormedAddCommGroup E_H]
    [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H] {p : ℕ}
    {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} {r : ℕ}
    (hred : SmoothStableReduction U V E r) (E₀ : E_Y × E_H → ℝ) (c : Fin p → E_Y → ℝ) {y : E_Y}
    (hE_const : ∀ (u : EuclideanSpace ℝ (Fin p)) (σ : E_H), (y, u) ∈ U → σ ∈ V →
      E ((y, u), σ) = E₀ (y, σ) + ∑ i : Fin p, u i * c i y)
    {u₀ u₁ : EuclideanSpace ℝ (Fin p)} (hu₀ : (y, u₀) ∈ U) (hu₁ : (y, u₁) ∈ U) :
    minimizerSection hred (y, u₁) = minimizerSection hred (y, u₀) := by
  refine (eq_minimizerSection hred hu₁ (minimizerSection_mem hred hu₀) fun τ hτ ↦ ?_).symm
  have hm := minimizerSection_mem hred hu₀; have h0 := minimizerSection_le hred hu₀ hτ
  rw [hE_const u₀ _ hu₀ hm, hE_const u₀ τ hu₀ hτ, add_le_add_iff_right] at h0
  rwa [hE_const u₁ _ hu₁ hm, hE_const u₁ τ hu₁ hτ, add_le_add_iff_right]

/-- Appendix A.5: if $\{y\} \times [0, 1]^p \subseteq U$ and each $\Delta_i(y, \sigma) = c_i(y)$
is constant in $\sigma$, then $\sigma_\star(y, \cdot)$ is invariant and $\delta_T\bar E = 0$. -/
theorem factorialContrast_eq_zero_of_fiber_const {E_Y E_H : Type*}
    [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [NormedAddCommGroup E_H]
    [InnerProductSpace ℝ E_H] [FiniteDimensional ℝ E_H] {p : ℕ}
    {U : Set (E_Y × EuclideanSpace ℝ (Fin p))} {V : Set E_H}
    {E : (E_Y × EuclideanSpace ℝ (Fin p)) × E_H → ℝ} (E₀ : E_Y × E_H → ℝ)
    (c : Fin p → E_Y → ℝ) {r : ℕ} (hred : SmoothStableReduction U V E r) {y : E_Y}
    (hE_const : ∀ (u : EuclideanSpace ℝ (Fin p)) (σ : E_H), (y, u) ∈ U → σ ∈ V →
      E ((y, u), σ) = E₀ (y, σ) + ∑ i : Fin p, u i * c i y)
    (hy : ∀ u : Fin p → ℝ, (∀ k, u k ∈ Set.Icc (0 : ℝ) 1) → (y, WithLp.toLp 2 u) ∈ U)
    {T : Finset (Fin p)} (hT : 2 ≤ T.card) :
    (∀ u : EuclideanSpace ℝ (Fin p), (y, u) ∈ U →
      minimizerSection hred (y, u) = minimizerSection hred (y, 0)) ∧
      factorialContrast (fun u : Fin p → ℝ ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) T = 0 := by
  have hy0 : (y, 0) ∈ U := by simpa using hy 0 fun _ ↦ ⟨le_rfl, zero_le_one⟩
  refine ⟨fun u hu ↦ minimizerSection_eq_of_fiber_const hred E₀ c hE_const hy0 hu, ?_⟩
  set g : (Fin p → ℝ) → ℝ := fun u ↦ E₀ (y, minimizerSection hred (y, 0)) + ∑ i, u i * c i y
  have hcongr : factorialContrast (fun u ↦ reducedEnergy hred (y, WithLp.toLp 2 u)) T =
      factorialContrast g T := Finset.sum_congr rfl fun B _ ↦ by
    have hB := hy (fun i ↦ if i ∈ B then 1 else 0) fun k ↦ by split_ifs <;> simp [zero_le_one]
    dsimp only
    rw [reducedEnergy_def, minimizerSection_eq_of_fiber_const hred E₀ c hE_const hy0 hB,
      hE_const _ _ hB (minimizerSection_mem hred hy0)]
  obtain ⟨k, hkT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, haT'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hkT]; omega)
  rw [hcongr, ← Finset.insert_erase hkT, factorialContrast_insert g (Finset.notMem_erase k T),
    show factorialContrast (fun u ↦ g (Function.update u k 1)) (T.erase k) -
        factorialContrast (fun u ↦ g (Function.update u k 0)) (T.erase k) =
        factorialContrast (fun _ ↦ c k y) (T.erase k) from by
      simp only [factorialContrast, g, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]; simp,
    ← Finset.insert_erase haT', factorialContrast_insert _ (Finset.notMem_erase a _), sub_self]

end

end Papers.arxiv_2607_06723
