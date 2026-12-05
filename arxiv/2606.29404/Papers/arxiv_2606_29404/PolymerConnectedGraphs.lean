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

public import Papers.arxiv_2606_29404.PolymerGas
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Connected-Graph Expansion of the Polymer Mayer Series

This module formalizes the classical connected-graph tuple expansion of the polymer Mayer series
$\Omega_\Lambda(w)$ (Subsection 2.6, display at line 364) from `arXiv:2606.29404v1` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».polymerMayerSeries_eq_tsum_nat`: expansion
  $\Omega_\Lambda(w) = \sum_{n \in \mathbb N_0} \frac{1}{n!}
  \sum_{\mathbf P \in \mathbb P(\Lambda)^n} \big(\prod_{j=1}^n w(P_j)\big)
  \sum_{\mathfrak g \in \mathfrak{CG}_n} \prod_{e \in \mathfrak g}
  (-\mathbf 1_{\{\bigcap_{j \in e} P_j \ne \varnothing\}})$ under the Gruber-Kunz criterion.
* `Papers.«arxiv-2606.29404».polymerMayerSeries_eq_tsum_pnat`: positive-integer
  ($n \in \mathbb N_+$) version of the same connected-graph expansion.

## Source correspondence

* `arXiv:2606.29404v1`, Subsection 2.6 (display at line 364) and Subsection 2.7
  (`\label{thm:dobrushin-sokal-polymer}`, display at line 405).
-/

public section

namespace Papers.arxiv_2606_29404

open scoped ENNReal NNReal

private lemma finset_sum_finsupp_apply {ι Y : Type*} (s : Finset ι) (f : ι → Y →₀ ℕ) (y : Y) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma configCard_eq_zero_iff_pcg {Y : Type*} {n : Y →₀ ℕ} :
    configCard n = 0 ↔ n = 0 := by
  rw [configCard_def, Finsupp.sum]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext y
  by_cases hy : y ∈ n.support
  · exact Finset.sum_eq_zero_iff.mp h y hy
  · exact Finsupp.notMem_support_iff.mp hy

private lemma configCard_tupleConfig {J Y : Type*} [Fintype J] (Ps : J → Y) :
    configCard (tupleConfig Ps) = Fintype.card J := by
  classical
  rw [tupleConfig_def]
  have h : ∀ s : Finset J, configCard (∑ j ∈ s, diracConfig (Ps j)) = s.card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, configCard_add, configCard_diracConfig, ih,
        Finset.card_insert_of_notMem ha, Nat.add_comm]
  simpa using h Finset.univ

private lemma configFactorial_diracConfig_add_pcg {Y : Type*} (y : Y) (n : Y →₀ ℕ) :
    configFactorial (diracConfig y + n) = (n y + 1) * configFactorial n := by
  classical
  have hsub : (diracConfig y + n).support ⊆ insert y n.support := fun z hz ↦ by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hz
    by_cases hzy : z = y
    · exact Finset.mem_insert.mpr (Or.inl hzy)
    · rw [diracConfig_apply_of_ne (Ne.symm hzy), zero_add] at hz
      exact Finset.mem_insert.mpr (Or.inr (Finsupp.mem_support_iff.mpr hz))
  have hprod1 : configFactorial (diracConfig y + n) =
      ∏ z ∈ insert y n.support, ((diracConfig y + n) z).factorial := by
    rw [configFactorial_def, Finsupp.prod]
    refine Finset.prod_subset hsub fun z _ hz ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hz, Nat.factorial_zero]
  have hprod2 : configFactorial n = ∏ z ∈ insert y n.support, (n z).factorial := by
    rw [configFactorial_def, Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_insert y n.support) fun z _ hz ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hz, Nat.factorial_zero]
  rw [hprod1, hprod2,
    ← Finset.mul_prod_erase (insert y n.support) _ (Finset.mem_insert_self y n.support),
    ← Finset.mul_prod_erase (insert y n.support) _ (Finset.mem_insert_self y n.support)]
  have her : ∏ z ∈ (insert y n.support).erase y, ((diracConfig y + n) z).factorial =
      ∏ z ∈ (insert y n.support).erase y, (n z).factorial :=
    Finset.prod_congr rfl fun z hz ↦ by
      rw [Finsupp.add_apply, diracConfig_apply_of_ne (Ne.symm (Finset.ne_of_mem_erase hz)),
        zero_add]
  rw [her, Finsupp.add_apply, diracConfig_apply_self, add_comm 1 (n y), Nat.factorial_succ,
    mul_assoc]

private lemma mem_support_of_tupleConfig_eq {J Y : Type*} [Fintype J] {Ps : J → Y} {n : Y →₀ ℕ}
    (h : tupleConfig Ps = n) (j : J) : Ps j ∈ n.support := by
  rw [Finsupp.mem_support_iff, ← h, tupleConfig_def, finset_sum_finsupp_apply]
  intro hsum
  have hj0 := Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
  rw [diracConfig_apply_self] at hj0
  exact Nat.one_ne_zero hj0

private lemma card_tupleConfig_fiber_mul_configFactorial {Y : Type*} [DecidableEq Y] {m : ℕ}
    (n : Y →₀ ℕ) (hn : configCard n = m) :
    (Finset.univ.filter fun Ps : Fin m → n.support ↦
        tupleConfig (fun j ↦ (Ps j).1) = n).card * configFactorial n = m.factorial := by
  classical
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := configCard_eq_zero_iff_pcg.mp hn
    subst hn0
    have hfilt : (Finset.univ.filter fun Ps : Fin 0 → (0 : Y →₀ ℕ).support ↦
        tupleConfig (fun j ↦ (Ps j).1) = 0) = Finset.univ := by
      ext Ps; simp [tupleConfig_def]
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      configFactorial_zero, mul_one, Nat.factorial_zero]
  | succ m ih =>
    let F : Finset (Fin (m + 1) → n.support) :=
      Finset.univ.filter fun Ps ↦ tupleConfig (fun j ↦ (Ps j).1) = n
    have hpart : F.card = ∑ y : n.support, (F.filter fun Ps ↦ Ps 0 = y).card := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset n.support)
        (fun Ps ↦ Ps 0)
      have hf : F.filter (fun Ps ↦ Ps 0 ∈ (Finset.univ : Finset n.support)) = F := by
        ext Ps; simp
      rw [hf] at h1
      exact h1.symm
    have hstep : ∀ y : n.support,
        (F.filter fun Ps ↦ Ps 0 = y).card * configFactorial n = n y.1 * m.factorial := fun y ↦ by
      let n' : Y →₀ ℕ := n - diracConfig y.1
      have hny_pos : 1 ≤ n y.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp y.2)
      have hn_eq : diracConfig y.1 + n' = n := by
        ext z; simp only [n', Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hzy : y.1 = z
        · subst hzy; rw [diracConfig_apply_self]; lia
        · rw [diracConfig_apply_of_ne hzy]; lia
      have hcard' : configCard n' = m := by
        have hc := congrArg configCard hn_eq
        rw [configCard_add, configCard_diracConfig, hn] at hc; lia
      have hsub' : n'.support ⊆ n.support := fun z hz ↦ by
        rw [Finsupp.mem_support_iff] at hz ⊢
        have hle : n' z ≤ n z := by
          have := congrArg (fun f : Y →₀ ℕ ↦ f z) hn_eq
          simp only [Finsupp.add_apply] at this; lia
        lia
      let F' : Finset (Fin m → n'.support) :=
        Finset.univ.filter fun Qs ↦ tupleConfig (fun j ↦ (Qs j).1) = n'
      have hcard_eq : (F.filter fun Ps ↦ Ps 0 = y).card = F'.card := by
        symm
        refine Finset.card_bij (fun Qs _ ↦ Fin.cons y fun j ↦ ⟨(Qs j).1, hsub' (Qs j).2⟩)
          ?_ ?_ ?_
        · intro Qs hQs
          have hQt : tupleConfig (fun j ↦ (Qs j).1) = n' := (Finset.mem_filter.mp hQs).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [tupleConfig_def, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [← tupleConfig_def, hQt, hn_eq]
        · intro Qs₁ _ Qs₂ _ heq
          funext j
          have hj := congrFun heq j.succ
          simp only [Fin.cons_succ] at hj
          exact Subtype.ext (congrArg (Subtype.val : n.support → Y) hj)
        · intro Ps hPs
          rcases Finset.mem_filter.mp hPs with ⟨hPF, hP0⟩
          have hPt : tupleConfig (fun j ↦ (Ps j).1) = n := (Finset.mem_filter.mp hPF).2
          have htail : tupleConfig (fun j : Fin m ↦ (Ps j.succ).1) = n' := by
            have h1 : diracConfig y.1 + tupleConfig (fun j : Fin m ↦ (Ps j.succ).1) =
                diracConfig y.1 + n' := by
              calc diracConfig y.1 + tupleConfig (fun j : Fin m ↦ (Ps j.succ).1)
                  = tupleConfig (fun j : Fin (m + 1) ↦ (Ps j).1) := by
                      rw [tupleConfig_def, tupleConfig_def, Fin.sum_univ_succ, hP0]
                _ = n := hPt
                _ = diracConfig y.1 + n' := hn_eq.symm
            exact add_left_cancel h1
          have hmem' : ∀ j : Fin m, (Ps j.succ).1 ∈ n'.support := fun j ↦
            mem_support_of_tupleConfig_eq htail j
          refine ⟨fun j ↦ ⟨(Ps j.succ).1, hmem' j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            htail⟩, ?_⟩
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [hP0]
          · intro k; simp
      have hfac : configFactorial n = n y.1 * configFactorial n' := by
        conv_lhs => rw [← hn_eq]
        rw [configFactorial_diracConfig_add_pcg]
        have hny' : n' y.1 + 1 = n y.1 := by
          have := congrArg (fun f : Y →₀ ℕ ↦ f y.1) hn_eq
          simp only [Finsupp.add_apply, diracConfig_apply_self] at this; lia
        rw [hny']
      rw [hcard_eq, hfac, ← mul_assoc, mul_comm F'.card (n y.1), mul_assoc, ih n' hcard']
    have hsum_card : ∑ y : n.support, n y.1 = m + 1 := by
      rw [← hn, configCard_def, Finsupp.sum, ← Finset.sum_coe_sort n.support]
    calc F.card * configFactorial n
        = (∑ y : n.support, (F.filter fun Ps ↦ Ps 0 = y).card) * configFactorial n := by
            rw [hpart]
      _ = ∑ y : n.support, (F.filter fun Ps ↦ Ps 0 = y).card * configFactorial n :=
            Finset.sum_mul _ _ _
      _ = ∑ y : n.support, n y.1 * m.factorial := Finset.sum_congr rfl fun y _ ↦ hstep y
      _ = (∑ y : n.support, n y.1) * m.factorial := (Finset.sum_mul _ _ _).symm
      _ = (m + 1) * m.factorial := by rw [hsum_card]
      _ = (m + 1).factorial := (Nat.factorial_succ m).symm

private lemma configPow_tupleConfig_eq_prod {Y M : Type*} [CommMonoid M] {m : ℕ} (w : Y → M)
    (Ps : Fin m → Y) :
    configPow w (tupleConfig Ps) = ∏ j : Fin m, w (Ps j) := by
  induction m with
  | zero => simp [tupleConfig_def]
  | succ m ih =>
    rw [tupleConfig_def, Fin.sum_univ_succ, ← tupleConfig_def, configPow_add,
      configPow_diracConfig, ih, Fin.prod_univ_succ]

private lemma configPow_restrict_of_sup_pcg {Y M : Type*} [CommMonoidWithZero M] {Λ : Set Y}
    {n : Y →₀ ℕ} (hn : IsSupportedOn n Λ) (w : Y → M) :
    configPow (restrictActivity Λ w) n = configPow w n := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun y hy ↦ by
    rw [restrictActivity_of_mem w (isSupportedOn_iff.mp hn y (Finsupp.mem_support_iff.mp hy))]

private lemma configPow_restrict_of_not_sup_pcg {Y M : Type*} [CommMonoidWithZero M] {Λ : Set Y}
    {n : Y →₀ ℕ} (hn : ¬ IsSupportedOn n Λ) (w : Y → M) :
    configPow (restrictActivity Λ w) n = 0 := by
  rw [isSupportedOn_iff] at hn; push Not at hn
  obtain ⟨y, hny, hyΛ⟩ := hn
  rw [configPow_def, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hny)
    (by rw [restrictActivity_of_notMem w hyΛ, zero_pow hny])]

private lemma tupleConfig_supported_iff {X : Type*} {Λ : Set X} {m : ℕ}
    (Ps : Fin m → Polymer X) :
    IsSupportedOn (tupleConfig Ps) (polymersIn Λ) ↔ ∀ j : Fin m, Ps j ∈ polymersIn Λ := by
  classical
  rw [isSupportedOn_iff]
  constructor
  · intro h j
    exact h (Ps j) (Finsupp.mem_support_iff.mp (mem_support_of_tupleConfig_eq rfl j))
  · intro hall P hP
    rw [tupleConfig_def, finset_sum_finsupp_apply] at hP
    rcases Finset.exists_ne_zero_of_sum_ne_zero hP with ⟨j, _, hj⟩
    have hPj : Ps j = P := by
      by_contra hne
      exact hj (diracConfig_apply_of_ne hne)
    exact hPj ▸ hall j

private lemma polymerUrsell_tupleConfig_eq_sum_connectedGraphs {X : Type*} {m : ℕ}
    (Ps : Fin m → Polymer X) :
    polymerUrsell (tupleConfig Ps) =
      ∑ g ∈ connectedGraphs (Fin m),
        ∏ e ∈ g, @ite _ (HasCommonSite Ps e) (Classical.propDecidable _) (-1 : ℂ) 0 := by
  rw [polymerUrsell_def, ursellFun_tupleConfig_eq_clusterUrsellTuple,
    clusterUrsellTuple_polymerPotential_eq_sum_connectedGraphs]

private lemma tsum_tuple_fiber_eq {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) (m : ℕ)
    (n : {n : Polymer X →₀ ℕ // configCard n = m}) :
    (∑' Ps : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1},
        (m.factorial : ℂ)⁻¹ *
          ((∏ j : Fin m, w (Ps.1 j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps.1 j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0)) =
      configPow (restrictActivity (polymersIn Λ) w) n.1 / (configFactorial n.1 : ℂ) *
        polymerUrsell n.1 := by
  classical
  by_cases hsup : IsSupportedOn n.1 (polymersIn Λ)
  · let F : Finset (Fin m → n.1.support) :=
      Finset.univ.filter fun Qs ↦ tupleConfig (fun j ↦ (Qs j).1) = n.1
    let e : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1} ≃ F :=
      { toFun := fun Ps ↦ ⟨fun j ↦ ⟨(Ps.1 j).1, mem_support_of_tupleConfig_eq Ps.2 j⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ps.2⟩⟩
        invFun := fun Qs ↦ ⟨fun j ↦ ⟨(Qs.1 j).1, isSupportedOn_iff.mp hsup _
          (Finsupp.mem_support_iff.mp (Qs.1 j).2)⟩, (Finset.mem_filter.mp Qs.2).2⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }
    have hconst : ∀ Ps : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1},
        (m.factorial : ℂ)⁻¹ *
          ((∏ j : Fin m, w (Ps.1 j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps.1 j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0) =
          (m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1) := fun Ps ↦ by
      rw [← polymerUrsell_tupleConfig_eq_sum_connectedGraphs (fun j ↦ (Ps.1 j).1),
        ← configPow_tupleConfig_eq_prod w (fun j ↦ (Ps.1 j).1), Ps.2]
    have hts : (∑' Ps : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1},
          (m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1)) =
        (F.card : ℂ) * ((m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1)) := by
      have h1 : (∑' Ps : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1},
            (m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1)) =
          ∑' _ : F, (m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1) :=
        e.tsum_eq fun _ : F ↦ (m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1)
      rw [h1, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [tsum_congr hconst, hts, configPow_restrict_of_sup_pcg hsup]
    have hcard_fac : (F.card : ℂ) * (configFactorial n.1 : ℂ) = (m.factorial : ℂ) := by
      exact_mod_cast card_tupleConfig_fiber_mul_configFactorial n.1 n.2
    have hmf0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnf0 : (configFactorial n.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (configFactorial_pos n.1).ne'
    have hratio : (F.card : ℂ) * (m.factorial : ℂ)⁻¹ = (configFactorial n.1 : ℂ)⁻¹ := by
      calc (F.card : ℂ) * (m.factorial : ℂ)⁻¹
          = (F.card : ℂ) * ((F.card : ℂ) * (configFactorial n.1 : ℂ))⁻¹ := by rw [hcard_fac]
        _ = (F.card : ℂ) * ((configFactorial n.1 : ℂ)⁻¹ * (F.card : ℂ)⁻¹) := by
            rw [mul_inv_rev]
        _ = (configFactorial n.1 : ℂ)⁻¹ := by
            have hFc0 : (F.card : ℂ) ≠ 0 := by
              intro h0
              rw [h0, zero_mul] at hcard_fac
              exact hmf0 hcard_fac.symm
            rw [mul_left_comm, mul_inv_cancel₀ hFc0, mul_one]
    calc (F.card : ℂ) * ((m.factorial : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1))
        = ((F.card : ℂ) * (m.factorial : ℂ)⁻¹) * (configPow w n.1 * polymerUrsell n.1) := by ring
      _ = (configFactorial n.1 : ℂ)⁻¹ * (configPow w n.1 * polymerUrsell n.1) := by rw [hratio]
      _ = configPow w n.1 / (configFactorial n.1 : ℂ) * polymerUrsell n.1 := by
          rw [div_eq_mul_inv]; ring
  · have hemp : IsEmpty {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n.1} :=
      ⟨fun ⟨Ps, hPs⟩ ↦ hsup (hPs ▸ (tupleConfig_supported_iff (fun j ↦ (Ps j).1)).mpr fun j ↦
        (Ps j).2)⟩
    rw [tsum_empty, configPow_restrict_of_not_sup_pcg hsup, zero_div, zero_mul]

/-- Connected-graph tuple expansion of the polymer Mayer series over $m \in \mathbb N_0$
(Subsection 2.6, display at line 364): under the Gruber-Kunz criterion on an $r$-finite reference
volume $\Lambda \subseteq \mathbb X$, the tuple sum converges absolutely at each order $m$ and
sums over $m \in \mathbb N_0$ to $\Omega_\Lambda(w)$. -/
theorem polymerMayerSeries_eq_tsum_nat {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α y)) P.1.1 ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    polymerMayerSeries w Λ =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ *
        ∑' Ps : Fin m → polymersIn Λ,
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0 := by
  classical
  let wNeg : Polymer X → ℂ := fun P ↦ ((-‖w P‖ : ℝ) : ℂ)
  have hsum_norm_cfg : Summable (fun n : Polymer X →₀ ℕ ↦
      ‖configPow (restrictActivity (polymersIn Λ) w) n / (configFactorial n : ℂ) *
        polymerUrsell n‖) := by
    have hGK_neg : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
        ‖wNeg P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α y)) P.1.1 ≤
          ENNReal.ofReal (α x) := fun x ↦
      (tsum_congr fun P ↦ congrArg (· * _) (by
        dsimp only [wNeg]
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (norm_nonneg _), ofReal_norm])).trans_le (hGK x)
    have hsum_neg := (gruber_kunz_summable hp hGK_neg hΛ).2
    have hre_sum : Summable (fun n : Polymer X →₀ ℕ ↦
        -(configPow (restrictActivity (polymersIn Λ) wNeg) n /
          (configFactorial n : ℂ) * polymerUrsell n).re) :=
      (Complex.reCLM.summable hsum_neg).neg
    refine hre_sum.congr fun n ↦ ?_
    by_cases h0 : n = 0
    · subst h0; simp [polymerUrsell_def]
    · by_cases hsup : IsSupportedOn n (polymersIn Λ)
      · rw [configPow_restrict_of_sup_pcg hsup, configPow_restrict_of_sup_pcg hsup]
        have hneg_pow : configPow wNeg n =
            (-1 : ℂ) ^ configCard n * ((‖configPow w n‖ : ℝ) : ℂ) := by
          rw [configPow_def, configPow_def, configCard_def, Finsupp.prod, Finsupp.prod,
            Finsupp.sum, Complex.norm_prod, Complex.ofReal_prod, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun P _ ↦ ?_
          rw [Complex.norm_pow, Complex.ofReal_pow, ← mul_pow]
          congr 1; simp [wNeg]
        have hcard_pos : 0 < configCard n :=
          Nat.pos_of_ne_zero (configCard_eq_zero_iff_pcg.not.mpr h0)
        let J := Σ P : n.support, Fin (n P.1)
        have hJ_card : Fintype.card J = configCard n := by
          rw [Fintype.card_sigma, configCard_def, Finsupp.sum, ← Finset.sum_coe_sort n.support]
          exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_fin _
        have hJ_ne : Nonempty J := Fintype.card_pos_iff.mp (hJ_card.symm ▸ hcard_pos)
        have hJ_tup : tupleConfig (fun j : J ↦ j.1.1) = n := by
          ext P; rw [tupleConfig_def, finset_sum_finsupp_apply]
          by_cases hP : P ∈ n.support
          · have h1 : ∑ j : J, diracConfig j.1.1 P =
                ∑ Q : n.support, ∑ _ : Fin (n Q.1), diracConfig Q.1 P :=
              Fintype.sum_sigma fun j : J ↦ diracConfig j.1.1 P
            rw [h1, Finset.sum_eq_single ⟨P, hP⟩]
            · simp
            · intro Q _ hQ
              have hne : Q.1 ≠ P := fun h ↦ hQ (Subtype.ext h)
              simp [diracConfig_apply_of_ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finsupp.notMem_support_iff.mp hP]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : j.1.1 ≠ P := fun h ↦ hP (h ▸ j.1.2)
            exact diracConfig_apply_of_ne hne
        have hurs_alt : polymerUrsell n =
            (-1 : ℂ) ^ (configCard n - 1) * ((‖polymerUrsell n‖ : ℝ) : ℂ) := by
          have h1 : polymerUrsell n = clusterUrsellTuple polymerPotential (fun j : J ↦ j.1.1) := by
            calc polymerUrsell n
                = polymerUrsell (tupleConfig (fun j : J ↦ j.1.1)) :=
                    congrArg polymerUrsell hJ_tup.symm
              _ = clusterUrsellTuple polymerPotential (fun j : J ↦ j.1.1) := by
                    rw [polymerUrsell_def, ursellFun_tupleConfig_eq_clusterUrsellTuple]
          rw [h1, clusterUrsellTuple_polymerPotential_eq_alternating_norm, hJ_card]
          simp
        have hpow_neg : (-1 : ℂ) ^ configCard n * (-1 : ℂ) ^ (configCard n - 1) = -1 := by
          rw [← pow_add]
          have hodd : configCard n + (configCard n - 1) = 2 * (configCard n - 1) + 1 := by lia
          rw [hodd, pow_succ, pow_mul]; norm_num
        have hval : configPow wNeg n / (configFactorial n : ℂ) * polymerUrsell n =
            -(((‖configPow w n‖ / (configFactorial n : ℝ) * ‖polymerUrsell n‖ : ℝ) : ℂ)) := by
          calc configPow wNeg n / (configFactorial n : ℂ) * polymerUrsell n
              = (-1 : ℂ) ^ configCard n * ((‖configPow w n‖ : ℝ) : ℂ) /
                  (configFactorial n : ℂ) *
                  ((-1 : ℂ) ^ (configCard n - 1) * ((‖polymerUrsell n‖ : ℝ) : ℂ)) := by
                    rw [hneg_pow]; congr 1
            _ = ((-1 : ℂ) ^ configCard n * (-1 : ℂ) ^ (configCard n - 1)) *
                  (((‖configPow w n‖ : ℝ) : ℂ) / (configFactorial n : ℂ) *
                    ((‖polymerUrsell n‖ : ℝ) : ℂ)) := by ring
            _ = -(((‖configPow w n‖ / (configFactorial n : ℝ) * ‖polymerUrsell n‖ : ℝ) : ℂ)) := by
                rw [hpow_neg, neg_one_mul]; push_cast; rfl
        rw [hval, Complex.neg_re, Complex.ofReal_re, neg_neg, norm_mul, norm_div,
          Complex.norm_natCast]
      · simp [configPow_restrict_of_not_sup_pcg hsup]
  let f : (Σ m : ℕ, Fin m → polymersIn Λ) → ℂ := fun p ↦
    (p.1.factorial : ℂ)⁻¹ *
      ((∏ j : Fin p.1, w (p.2 j).1) *
        ∑ g ∈ connectedGraphs (Fin p.1),
          ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (p.2 j).1) e)
            (Classical.propDecidable _) (-1 : ℂ) 0)
  let g : (Σ m : ℕ, Fin m → polymersIn Λ) → Polymer X →₀ ℕ := fun p ↦
    tupleConfig (fun j ↦ (p.2 j).1)
  have hf_norm_sum : Summable (fun p : Σ m : ℕ, Fin m → polymersIn Λ ↦ ‖f p‖) := by
    have hfib_sum : ∀ n : Polymer X →₀ ℕ,
        Summable (fun p : {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n} ↦ ‖f p.1‖) ∧
        (∑' p : {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n}, ‖f p.1‖) =
          ‖configPow (restrictActivity (polymersIn Λ) w) n / (configFactorial n : ℂ) *
            polymerUrsell n‖ := fun n ↦ by
      let m := configCard n
      have hcard_eq : ∀ p : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n}, p.1.1 = m := fun p ↦ by
        have hc := congrArg configCard p.2
        dsimp only [g] at hc
        rw [configCard_tupleConfig, Fintype.card_fin] at hc
        exact hc
      let e : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n} ≃
          {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n} :=
        { toFun := fun p ↦
            ⟨fun j ↦ p.1.2 (j.cast (hcard_eq p).symm), by
              have hcast : ∀ (k : ℕ) (hk : k = m) (Ps : Fin k → polymersIn Λ),
                  tupleConfig (fun j : Fin m ↦ (Ps (j.cast hk.symm)).1) =
                    tupleConfig (fun j : Fin k ↦ (Ps j).1) := fun k hk Ps ↦ by
                subst hk; rfl
              rw [hcast p.1.1 (hcard_eq p) p.1.2]; exact p.2⟩
          invFun := fun Ps ↦ ⟨⟨m, Ps.1⟩, Ps.2⟩
          left_inv := fun ⟨⟨k, Ps⟩, hp⟩ ↦ by
            have hk : k = m := hcard_eq ⟨⟨k, Ps⟩, hp⟩
            subst hk; rfl
          right_inv := fun _ ↦ rfl }
      by_cases hsup : IsSupportedOn n (polymersIn Λ)
      · let F : Finset (Fin m → n.support) :=
          Finset.univ.filter fun Qs ↦ tupleConfig (fun j ↦ (Qs j).1) = n
        let e2 : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n} ≃ F :=
          { toFun := fun Ps ↦ ⟨fun j ↦ ⟨(Ps.1 j).1, mem_support_of_tupleConfig_eq Ps.2 j⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ps.2⟩⟩
            invFun := fun Qs ↦ ⟨fun j ↦ ⟨(Qs.1 j).1, isSupportedOn_iff.mp hsup _
              (Finsupp.mem_support_iff.mp (Qs.1 j).2)⟩, (Finset.mem_filter.mp Qs.2).2⟩
            left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }
        have : Finite {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n} :=
          Finite.of_equiv F (e.trans e2).symm
        refine ⟨Summable.of_finite, ?_⟩
        have hnorm_const : ∀ p : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n},
            ‖f p.1‖ = (m.factorial : ℝ)⁻¹ * (‖configPow w n‖ * ‖polymerUrsell n‖) := fun p ↦ by
          have hk : p.1.1 = m := hcard_eq p
          have hp2 : tupleConfig (fun j ↦ (p.1.2 j).1) = n := p.2
          dsimp only [f]
          rw [← polymerUrsell_tupleConfig_eq_sum_connectedGraphs (fun j ↦ (p.1.2 j).1),
            ← configPow_tupleConfig_eq_prod w (fun j ↦ (p.1.2 j).1), hp2, hk, norm_mul, norm_mul,
            norm_inv, Complex.norm_natCast]
        rw [tsum_congr hnorm_const, (e.trans e2).tsum_eq
          (fun _ : F ↦ (m.factorial : ℝ)⁻¹ * (‖configPow w n‖ * ‖polymerUrsell n‖)),
          tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          configPow_restrict_of_sup_pcg hsup, norm_mul, norm_div, Complex.norm_natCast]
        have hcard_fac : (F.card : ℝ) * (configFactorial n : ℝ) = (m.factorial : ℝ) := by
          exact_mod_cast card_tupleConfig_fiber_mul_configFactorial n rfl
        have hmf0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hratio : (F.card : ℝ) * (m.factorial : ℝ)⁻¹ = (configFactorial n : ℝ)⁻¹ := by
          calc (F.card : ℝ) * (m.factorial : ℝ)⁻¹
              = (F.card : ℝ) * ((F.card : ℝ) * (configFactorial n : ℝ))⁻¹ := by rw [hcard_fac]
            _ = (F.card : ℝ) * ((configFactorial n : ℝ)⁻¹ * (F.card : ℝ)⁻¹) := by
                rw [mul_inv_rev]
            _ = (configFactorial n : ℝ)⁻¹ := by
                have hFc0 : (F.card : ℝ) ≠ 0 := by
                  intro h0
                  rw [h0, zero_mul] at hcard_fac
                  exact hmf0 hcard_fac.symm
                rw [mul_left_comm, mul_inv_cancel₀ hFc0, mul_one]
        calc (F.card : ℝ) * ((m.factorial : ℝ)⁻¹ * (‖configPow w n‖ * ‖polymerUrsell n‖))
            = ((F.card : ℝ) * (m.factorial : ℝ)⁻¹) * (‖configPow w n‖ * ‖polymerUrsell n‖) := by
                ring
          _ = (configFactorial n : ℝ)⁻¹ * (‖configPow w n‖ * ‖polymerUrsell n‖) := by rw [hratio]
          _ = ‖configPow w n‖ / (configFactorial n : ℝ) * ‖polymerUrsell n‖ := by
              rw [div_eq_mul_inv]; ring
      · have hemp : IsEmpty {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n} :=
          ⟨fun ⟨⟨k, Ps⟩, hp⟩ ↦ hsup (hp ▸ (tupleConfig_supported_iff (fun j ↦ (Ps j).1)).mpr fun j ↦
            (Ps j).2)⟩
        refine ⟨Summable.of_finite, ?_⟩
        rw [tsum_empty, configPow_restrict_of_not_sup_pcg hsup, zero_div, zero_mul, norm_zero]
    have hsum_tsum : Summable (fun n : Polymer X →₀ ℕ ↦
        ∑' p : {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n}, ‖f p.1‖) :=
      hsum_norm_cfg.congr fun n ↦ (hfib_sum n).2.symm
    have hsum_sigma : Summable (fun q : Σ n : Polymer X →₀ ℕ,
        {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n} ↦ ‖f q.2.1‖) :=
      (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ (hfib_sum n).1, hsum_tsum⟩
    let eFib : (Σ m : ℕ, Fin m → polymersIn Λ) ≃
        Σ n : Polymer X →₀ ℕ, {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n} :=
      { toFun := fun p ↦ ⟨g p, ⟨p, rfl⟩⟩
        invFun := fun q ↦ q.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
    exact eFib.summable_iff.mpr hsum_sigma
  have hf_sum : Summable f := Summable.of_norm hf_norm_sum
  have hsum_m : ∀ m : ℕ, Summable (fun Ps : Fin m → polymersIn Λ ↦ f ⟨m, Ps⟩) :=
    fun m ↦ hf_sum.sigma_factor m
  have htsum_sigma : ∑' p : Σ m : ℕ, Fin m → polymersIn Λ, f p =
      ∑' m : ℕ, ∑' Ps : Fin m → polymersIn Λ, f ⟨m, Ps⟩ := hf_sum.tsum_sigma' hsum_m
  have htsum_rhs : (∑' m : ℕ, ∑' Ps : Fin m → polymersIn Λ, f ⟨m, Ps⟩) =
      ∑' m : ℕ, (m.factorial : ℂ)⁻¹ *
        ∑' Ps : Fin m → polymersIn Λ,
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0 :=
    tsum_congr fun m ↦ by
      dsimp only [f]
      rw [tsum_mul_left]
  have htsum_cfg : ∑' p : Σ m : ℕ, Fin m → polymersIn Λ, f p = polymerMayerSeries w Λ := by
    let eFib : (Σ m : ℕ, Fin m → polymersIn Λ) ≃
        Σ n : Polymer X →₀ ℕ, {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n} :=
      { toFun := fun p ↦ ⟨g p, ⟨p, rfl⟩⟩
        invFun := fun q ↦ q.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
    have hsum_sig : Summable (fun q : Σ n : Polymer X →₀ ℕ,
        {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n} ↦ f q.2.1) :=
      eFib.summable_iff.mp hf_sum
    have hts_eq : ∑' p : Σ m : ℕ, Fin m → polymersIn Λ, f p =
        ∑' q : Σ n : Polymer X →₀ ℕ, {p : Σ m : ℕ, Fin m → polymersIn Λ // g p = n}, f q.2.1 :=
      eFib.tsum_eq fun q ↦ f q.2.1
    rw [hts_eq, hsum_sig.tsum_sigma' (fun n ↦ hsum_sig.sigma_factor n),
      polymerMayerSeries_def, volMayerSeries_def, mayerSeries_def, poissonEval_def]
    refine tsum_congr fun n ↦ ?_
    let m := configCard n
    have hcard_eq : ∀ p : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n}, p.1.1 = m := fun p ↦ by
      have hc := congrArg configCard p.2
      dsimp only [g] at hc
      rw [configCard_tupleConfig, Fintype.card_fin] at hc
      exact hc
    let e : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n} ≃
        {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n} :=
      { toFun := fun p ↦
          ⟨fun j ↦ p.1.2 (j.cast (hcard_eq p).symm), by
            have hcast : ∀ (k : ℕ) (hk : k = m) (Ps : Fin k → polymersIn Λ),
                tupleConfig (fun j : Fin m ↦ (Ps (j.cast hk.symm)).1) =
                  tupleConfig (fun j : Fin k ↦ (Ps j).1) := fun k hk Ps ↦ by
              subst hk; rfl
            rw [hcast p.1.1 (hcard_eq p) p.1.2]; exact p.2⟩
        invFun := fun Ps ↦ ⟨⟨m, Ps.1⟩, Ps.2⟩
        left_inv := fun ⟨⟨k, Ps⟩, hp⟩ ↦ by
          have hk : k = m := hcard_eq ⟨⟨k, Ps⟩, hp⟩
          subst hk; rfl
        right_inv := fun _ ↦ rfl }
    let hfun : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n} → ℂ := fun Ps ↦
      (m.factorial : ℂ)⁻¹ *
        ((∏ j : Fin m, w (Ps.1 j).1) *
          ∑ g ∈ connectedGraphs (Fin m),
            ∏ e' ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps.1 j).1) e')
              (Classical.propDecidable _) (-1 : ℂ) 0)
    have hf_congr : ∀ p : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n}, f p.1 = hfun (e p) :=
      fun p ↦ by
        have hk : p.1.1 = m := hcard_eq p
        rcases p with ⟨⟨k, Ps⟩, hp⟩
        dsimp only at hk
        subst hk; rfl
    have he_ts : ∑' p : {p : Σ k : ℕ, Fin k → polymersIn Λ // g p = n}, hfun (e p) =
        ∑' Ps : {Ps : Fin m → polymersIn Λ // tupleConfig (fun j ↦ (Ps j).1) = n}, hfun Ps :=
      e.tsum_eq hfun
    rw [tsum_congr hf_congr, he_ts, tsum_tuple_fiber_eq w Λ m ⟨n, rfl⟩, polymerUrsell_def]
  rw [← htsum_cfg, htsum_sigma, htsum_rhs]

/-- Positive-integer ($m \in \mathbb N_+$) connected-graph tuple expansion of the polymer Mayer
series (Subsection 2.6, display at line 364, and Theorem 2.4, display at line 405). -/
theorem polymerMayerSeries_eq_tsum_pnat {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun y ↦ ENNReal.ofReal (1 + α y)) P.1.1 ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    polymerMayerSeries w Λ =
      ∑' m : ℕ+, ((m : ℕ).factorial : ℂ)⁻¹ *
        ∑' Ps : Fin m → polymersIn Λ,
          (∏ j : Fin m, w (Ps j).1) *
            ∑ g ∈ connectedGraphs (Fin m),
              ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
                (Classical.propDecidable _) (-1 : ℂ) 0 := by
  rw [polymerMayerSeries_eq_tsum_nat hp hGK hΛ]
  let term : ℕ → ℂ := fun m ↦ (m.factorial : ℂ)⁻¹ *
    ∑' Ps : Fin m → polymersIn Λ,
      (∏ j : Fin m, w (Ps j).1) *
        ∑ g ∈ connectedGraphs (Fin m),
          ∏ e ∈ g, @ite _ (HasCommonSite (fun j ↦ (Ps j).1) e)
            (Classical.propDecidable _) (-1 : ℂ) 0
  have hterm0 : term 0 = 0 := by
    have hcg0 : connectedGraphs (Fin 0) = ∅ := by
      ext g; simp only [mem_connectedGraphs, Finset.notMem_empty, iff_false, not_and]
      intro _ hc; rcases hc.nonempty with ⟨j⟩; exact j.elim0
    simp [term, hcg0]
  have hpnat : (∑' m : ℕ, term m) = ∑' m : ℕ+, term (m : ℕ) :=
    tsum_eq_tsum_of_ne_zero_bij (fun (m : Function.support fun k : ℕ+ ↦ term (k : ℕ)) ↦ (m.1 : ℕ))
      (fun _ _ h ↦ Subtype.ext (PNat.coe_injective h))
      (fun m hm ↦ by
        have hm0 : m ≠ 0 := fun h ↦ by simp [h, hterm0] at hm
        exact ⟨⟨⟨m, Nat.pos_of_ne_zero hm0⟩, hm⟩, rfl⟩)
      fun _ ↦ rfl
  exact hpnat

end Papers.arxiv_2606_29404
