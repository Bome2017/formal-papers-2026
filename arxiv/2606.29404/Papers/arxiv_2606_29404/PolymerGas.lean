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

public import Papers.arxiv_2606_29404.PolymerGraphs
public import Papers.arxiv_2606_29404.WeightProducts
public import Papers.arxiv_2606_29404.ConditionalBoltzmann
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Algebra.Polynomial.Splits

/-!
# Polymer Partition Functions, Mayer Series, and the Gruber-Kunz Criterion
Finite-volume polymer partition representations and Proposition 5.2 (`\label{prop:gruber-kunz}`)
of `arXiv:2606.29404v1` under standard Lean axioms.
## Main declarations
* `Papers.«arxiv-2606.29404».polymersInFinset`, `polymerPartitionFun_eq_sum_finset`,
  `polymerPartitionFun_empty`, `polymerPartitionFun_insert`: finite-volume representations.
* `Papers.«arxiv-2606.29404».polymerPartitionFun_ratio_bounds`, `polymerPartitionFun_prod_bounds`,
  `polymerPartitionFunReal_neg_norm_pos_and_bounds`: ratio bounds, product bounds, positivity.
* `Papers.«arxiv-2606.29404».gruber_kunz`, `gruber_kunz_summable`, `gruber_kunz_of_finset`:
  Gruber-Kunz convergence, bounds, and $\Xi_\Lambda(w) = \exp(\Omega_\Lambda(w)) \ne 0$.
## Source correspondence
* `arXiv:2606.29404v1`, Subsections 2.6 and 5.4 (`\label{prop:gruber-kunz}`).
-/

public section
namespace Papers.arxiv_2606_29404
open scoped ENNReal NNReal

/-! ### 1. Finite-Volume Polymer Partition Function Identities -/
/-- Finite set $\mathbb P(F) = \{P \subseteq F \mid P \ne \varnothing\}$ of polymers in $F$. -/
noncomputable def polymersInFinset {X : Type*} (F : Finset X) : Finset (Polymer X) :=
  @Finset.subtype (Finset X) Finset.Nonempty (Classical.decPred _) F.powerset
lemma polymersInFinset_def {X : Type*} (F : Finset X) : polymersInFinset F =
    @Finset.subtype _ Finset.Nonempty (Classical.decPred _) F.powerset := by
  unfold polymersInFinset; rfl
@[simp] theorem mem_polymersInFinset {X : Type*} {F : Finset X} {P : Polymer X} :
    P ∈ polymersInFinset F ↔ P.1 ⊆ F :=
  (@Finset.mem_subtype _ _ (Classical.decPred _) F.powerset P).trans Finset.mem_powerset
@[simp] theorem polymersInFinset_empty {X : Type*} : polymersInFinset (∅ : Finset X) = ∅ := by
  ext P; simp only [mem_polymersInFinset, Finset.subset_empty, Finset.notMem_empty, iff_false]
  exact P.2.ne_empty
private noncomputable def disjPolys {X : Type*} (F : Finset X) : Finset (Finset (Polymer X)) :=
  @Finset.filter _ (fun p : Finset (Polymer X) ↦ (p : Set (Polymer X)).PairwiseDisjoint
    Subtype.val) (Classical.decPred _) (polymersInFinset F).powerset
private lemma mem_disjPolys {X : Type*} {F : Finset X} {p : Finset (Polymer X)} : p ∈ disjPolys F ↔
    p ⊆ polymersInFinset F ∧ (p : Set (Polymer X)).PairwiseDisjoint Subtype.val := by
  unfold disjPolys; rw [@Finset.mem_filter _ _ (Classical.decPred _) _ p, Finset.mem_powerset]
private lemma single_le_configCard {Y : Type*} (n : Y →₀ ℕ) (y : Y) : n y ≤ configCard n := by
  classical
  rw [configCard_def, Finsupp.sum]
  exact if hy : y ∈ n.support then Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hy
    else by simp [Finsupp.notMem_support_iff.mp hy]
private lemma configPow_restrict_of_sup {Y M : Type*} [CommMonoidWithZero M] {Λ : Set Y}
    {n : Y →₀ ℕ} (hn : IsSupportedOn n Λ) (w : Y → M) :
    configPow (restrictActivity Λ w) n = configPow w n := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]
  exact Finset.prod_congr rfl fun y hy ↦ by
    rw [restrictActivity_of_mem w (isSupportedOn_iff.mp hn y (Finsupp.mem_support_iff.mp hy))]
private lemma configPow_restrict_of_not_sup {Y M : Type*} [CommMonoidWithZero M] {Λ : Set Y}
    {n : Y →₀ ℕ} (hn : ¬ IsSupportedOn n Λ) (w : Y → M) :
    configPow (restrictActivity Λ w) n = 0 := by
  obtain ⟨y, hny, hyΛ⟩ := by simpa [isSupportedOn_iff] using hn
  rw [configPow_def, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hny)
    (by rw [restrictActivity_of_notMem w hyΛ, zero_pow hny])]
private lemma finsetConfig_support_eq {Y : Type*} (p : Finset Y) :
    (finsetConfig p).support = p := by
  ext y; rw [Finsupp.mem_support_iff, finsetConfig_apply]; split_ifs with hy <;> simp [hy]
private lemma eq_finsetConfig_of_isSimpleConfig {Y : Type*} {n : Y →₀ ℕ} (hn : IsSimpleConfig n) :
    n = finsetConfig n.support := by
  ext y; rw [finsetConfig_apply]; split_ifs with hy
  · have := isSimpleConfig_iff.mp hn y; have := Finsupp.mem_support_iff.mp hy; lia
  · exact Finsupp.notMem_support_iff.mp hy
private lemma isSupportedOn_polymersIn_finset_iff {X : Type*} {n : Polymer X →₀ ℕ}
    {F : Finset X} : IsSupportedOn n (polymersIn (F : Set X)) ↔ n.support ⊆ polymersInFinset F := by
  simp [isSupportedOn_iff, Finset.subset_iff, mem_polymersIn, mem_polymersInFinset]
private lemma configPow_smul {Y : Type*} (t : ℂ) (u : Y → ℂ) (n : Y →₀ ℕ) :
    configPow (fun y ↦ t * u y) n = t ^ configCard n * configPow u n := by
  classical
  rw [configPow_def, configPow_def, configCard_def, Finsupp.prod, Finsupp.prod, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
private lemma configPow_ofReal {Y : Type*} (f : Y → ℝ) (n : Y →₀ ℕ) :
    configPow (fun y ↦ (f y : ℂ)) n = ((configPow f n : ℝ) : ℂ) := by
  rw [configPow_def, configPow_def, Finsupp.prod, Finsupp.prod]; push_cast; rfl
private lemma enorm_restrictActivity_poly {X : Type*} (Λ : Set X) (w : Polymer X → ℂ) :
    (fun P ↦ ‖restrictActivity (polymersIn Λ) w P‖ₑ) =
      restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ := by
  ext P; by_cases hP : P ∈ polymersIn Λ <;> simp [hP]
private lemma enorm_ofReal_norm (z : ℂ) : ‖(‖z‖ : ℂ)‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), ofReal_norm]
private lemma configPow_norm_nonneg {Y : Type*} (w : Y → ℂ) (n : Y →₀ ℕ) :
    0 ≤ configPow (fun y ↦ ‖w y‖) n := by
  rw [configPow_def, Finsupp.prod]; exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
private lemma polymerPartitionFun_eq_pe {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerPartitionFun w Λ = poissonEval (restrictActivity (polymersIn Λ) w) polymerBoltzmann := by
  rw [polymerPartitionFun_def, volPartitionFun_def, partitionFun_def]
  congr 1; ext n; exact (polymerBoltzmann_def n).symm
private lemma polymerMayerSeries_eq_pe {X : Type*} (w : Polymer X → ℂ) (Λ : Set X) :
    polymerMayerSeries w Λ = poissonEval (restrictActivity (polymersIn Λ) w) polymerUrsell := by
  rw [polymerMayerSeries_def, volMayerSeries_def, mayerSeries_def]
  congr 1; ext n; exact (polymerUrsell_def n).symm
private noncomputable def absTerm {X : Type*} (w : Polymer X → ℂ) (c : (Polymer X →₀ ℕ) → ℝ)
    (n : Polymer X →₀ ℕ) : ℝ := configPow (fun P ↦ ‖w P‖) n / (configFactorial n : ℝ) * c n
private lemma absTerm_nonneg {X : Type*} {w : Polymer X → ℂ} {c : (Polymer X →₀ ℕ) → ℝ}
    {n : Polymer X →₀ ℕ} (hc : 0 ≤ c n) : 0 ≤ absTerm w c n :=
  mul_nonneg (div_nonneg (configPow_norm_nonneg w n) (Nat.cast_nonneg _)) hc
private lemma hGK_mono {X : Type*} {α : X → ℝ} {w u : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (hu : ∀ P, ‖u P‖ ≤ ‖w P‖) (y : X) : ∑' P : {P : Polymer X // y ∈ P.1},
      ‖u P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y) :=
  (tsum_le_tsum fun P ↦ mul_le_mul' (by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hu P.1)) le_rfl).trans
    (hGK y)

/-- Finite-volume subset-sum representation $\Xi_F(w) = \sum_{\mathfrak p \subseteq \mathbb P(F)}
\mathbf 1_{\text{disjoint}(\mathfrak p)} \prod_{P \in \mathfrak p} w(P)$ for $F \Subset
\mathbb X$. -/
theorem polymerPartitionFun_eq_sum_finset {X : Type*} (w : Polymer X → ℂ) (F : Finset X) :
    polymerPartitionFun w (F : Set X) = ∑ p ∈ (polymersInFinset F).powerset,
      @ite _ ((p : Set (Polymer X)).PairwiseDisjoint Subtype.val)
        (Classical.propDecidable _) (∏ P ∈ p, w P) 0 := by
  classical
  rw [polymerPartitionFun_eq_pe, poissonEval_def,
    tsum_eq_sum (s := (polymersInFinset F).powerset.image (finsetConfig : Finset _ → _)) ?_]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ by
      simpa [finsetConfig_support_eq] using congrArg Finsupp.support h]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [configPow_restrict_of_sup (isSupportedOn_polymersIn_finset_iff.mpr (by
        simpa [finsetConfig_support_eq] using Finset.mem_powerset.mp hp)), configPow_finsetConfig,
      finsetPow_def, configFactorial_eq_one_of_isSimpleConfig (isSimpleConfig_finsetConfig p),
      Nat.cast_one, div_one, polymerBoltzmann_finsetConfig]; split_ifs <;> simp
  · intro n hn; by_cases hs : IsSimpleConfig n
    · by_cases hsup : IsSupportedOn n (polymersIn (F : Set X))
      · exact (hn (Finset.mem_image.mpr ⟨n.support, Finset.mem_powerset.mpr
          (isSupportedOn_polymersIn_finset_iff.mp hsup),
          (eq_finsetConfig_of_isSimpleConfig hs).symm⟩)).elim
      · rw [configPow_restrict_of_not_sup hsup, zero_div, zero_mul]
    · rw [polymerBoltzmann_def, (isSimplePotential_polymerPotential
        X).boltzmannFactor_eq_zero_of_not_isSimpleConfig hs, mul_zero]
private lemma polymerPartitionFun_eq_sum_disjPolys {X : Type*} (w : Polymer X → ℂ)
    (F : Finset X) : polymerPartitionFun w (F : Set X) = ∑ p ∈ disjPolys F, ∏ P ∈ p, w P := by
  classical
  rw [polymerPartitionFun_eq_sum_finset]; unfold disjPolys; rw [Finset.sum_filter]

/-- Empty-volume normalization $\Xi_\varnothing(w) = 1$. -/
@[simp] theorem polymerPartitionFun_empty {X : Type*} (w : Polymer X → ℂ) :
    polymerPartitionFun w (∅ : Set X) = 1 := by
  rw [← Finset.coe_empty, polymerPartitionFun_eq_sum_finset, polymersInFinset_empty,
    Finset.powerset_empty, Finset.sum_singleton]
  split_ifs with h <;> [simp; exact absurd (by simp) h]

/-- Single-site recursive expansion $\Xi_F(w) = \Xi_{F \setminus \{x\}}(w) +
\sum_{P \in \mathbb P(F),\, x \in P} w(P) \Xi_{F \setminus P}(w)$. -/
theorem polymerPartitionFun_insert {X : Type*} [DecidableEq X] (w : Polymer X → ℂ)
    (F : Finset X) (x : X) : polymerPartitionFun w (F : Set X) =
      polymerPartitionFun w ((F.erase x : Finset X) : Set X) +
        ∑ P ∈ (polymersInFinset F).filter (fun P ↦ x ∈ P.1),
          w P * polymerPartitionFun w ((F \ P.1 : Finset X) : Set X) := by
  classical
  simp_rw [polymerPartitionFun_eq_sum_disjPolys, Finset.mul_sum]
  rw [← Finset.sum_filter_not_add_sum_filter (disjPolys F) (fun p ↦ ∃ P ∈ p, x ∈ P.1)]; congr 1
  · refine Finset.sum_congr (by
      ext p; simp only [Finset.mem_filter, mem_disjPolys, Finset.subset_iff,
        mem_polymersInFinset, not_exists, not_and]
      exact ⟨fun ⟨⟨hs, hd⟩, hn⟩ ↦ ⟨fun P hP ↦ Finset.subset_erase.mpr ⟨hs hP, hn P hP⟩, hd⟩,
        fun ⟨hs, hd⟩ ↦ ⟨⟨fun P hP ↦ (Finset.subset_erase.mp (hs hP)).1, hd⟩,
          fun P hP ↦ (Finset.subset_erase.mp (hs hP)).2⟩⟩) fun _ _ ↦ rfl
  · have hsdiff {P : Polymer X} {q} (hq : q ∈ disjPolys (F \ P.1)) {Q} (hQ : Q ∈ q) :
        Q ∈ polymersInFinset F ∧ Disjoint Q.1 P.1 :=
      (Finset.subset_sdiff.mp (mem_polymersInFinset.mp ((mem_disjPolys.mp hq).1 hQ))).imp_left
        mem_polymersInFinset.mpr
    have hnd {P : Polymer X} {q} (hq : q ∈ disjPolys (F \ P.1)) : P ∉ q := fun h ↦
      let ⟨_, hy⟩ := P.2; Finset.disjoint_left.mp (hsdiff hq h).2 hy hy
    rw [Finset.sum_sigma']; symm; refine Finset.sum_bij (fun p _ ↦ insert p.1 p.2)
      (fun ⟨P, q⟩ hPq ↦ by
        obtain ⟨⟨hPF, hxP⟩, hq⟩ := (Finset.mem_sigma.mp hPq).imp Finset.mem_filter.mp id
        exact Finset.mem_filter.mpr ⟨mem_disjPolys.mpr ⟨fun Q hQ ↦ (Finset.mem_insert.mp hQ).elim
          (· ▸ hPF) fun h ↦ (hsdiff hq h).1, Finset.coe_insert P q ▸ Set.pairwiseDisjoint_insert.mpr
          ⟨(mem_disjPolys.mp hq).2, fun B hB _ ↦ (hsdiff hq hB).2.symm⟩⟩,
          ⟨P, Finset.mem_insert_self P q, hxP⟩⟩)
      (fun ⟨P₁, q₁⟩ h₁ ⟨P₂, q₂⟩ h₂ heq ↦ by
        obtain ⟨⟨_, hx₁⟩, hq₁⟩ := (Finset.mem_sigma.mp h₁).imp Finset.mem_filter.mp id
        obtain ⟨⟨_, hx₂⟩, hq₂⟩ := (Finset.mem_sigma.mp h₂).imp Finset.mem_filter.mp id
        have hP : P₁ = P₂ := by_contra fun hne ↦ Finset.disjoint_left.mp (hsdiff hq₂
          ((Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self P₁ q₁)).elim (absurd · hne) id)).2
          hx₁ hx₂
        subst hP; exact congrArg (Sigma.mk P₁) (by
          simpa [Finset.erase_insert (hnd hq₁), Finset.erase_insert (hnd hq₂)] using
            congrArg (Finset.erase · P₁) heq))
      (fun p hp ↦ by
        obtain ⟨⟨hs, hd⟩, ⟨P, hPp, hxP⟩⟩ := (Finset.mem_filter.mp hp).imp_left mem_disjPolys.mp
        exact ⟨⟨P, p.erase P⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hs hPp, hxP⟩,
          mem_disjPolys.mpr ⟨fun Q hQ ↦ let ⟨hQP, hQp⟩ := Finset.mem_erase.mp hQ
            mem_polymersInFinset.mpr (Finset.subset_sdiff.mpr ⟨mem_polymersInFinset.mp (hs hQp),
              hd hQp hPp hQP⟩), hd.subset (Finset.erase_subset _ p)⟩⟩, Finset.insert_erase hPp⟩)
      fun ⟨P, q⟩ hPq ↦ (Finset.prod_insert (hnd (Finset.mem_sigma.mp hPq).2)).symm

/-! ### 2. Inductive Ratio Bounds and Real-Activity Positivity -/
private lemma sum_filter_le_of_hGK {X : Type*} [DecidableEq X] {r α : X → ℝ}
    (hp : IsDobrushinPair r α) {u : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖u P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) (y : X) :
    ∑ P ∈ (polymersInFinset F).filter (fun P ↦ y ∈ P.1), ‖u P‖ * ∏ z ∈ P.1, (1 + α z) ≤ α y := by
  let s := (polymersInFinset F).filter (fun P ↦ y ∈ P.1)
  refine (ENNReal.ofReal_le_ofReal_iff (hp.alpha_nonneg y)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun P _ ↦ mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun z _ ↦ by linarith [hp.alpha_nonneg z])]
  refine le_trans (le_of_eq ?_) ((sum_le_tsum (s.attach.map
    ⟨fun (P : {P : Polymer X // P ∈ s}) ↦ ⟨P.1, (Finset.mem_filter.mp P.2).2⟩, fun _ _ h ↦
      Subtype.ext (congrArg (fun q : {P : Polymer X // y ∈ P.1} ↦ q.1) h)⟩)).trans (hGK y))
  rw [Finset.sum_map, ← Finset.sum_attach s]; refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, finsetPow_def,
    ENNReal.ofReal_prod_of_nonneg fun z _ ↦ by linarith [hp.alpha_nonneg z]]; rfl

/-- Inductive ratio bounds for finite-volume polymer partition functions under the Gruber-Kunz
condition: $0 < |\Xi_F(u)|$ and $(1 - r(x)) |\Xi_{F \setminus \{x\}}(u)| \le |\Xi_F(u)| \le
(1 + r(x)) |\Xi_{F \setminus \{x\}}(u)|$ for every $x \in F$. -/
theorem polymerPartitionFun_ratio_bounds {X : Type*} [DecidableEq X] {r α : X → ℝ}
    (hp : IsDobrushinPair r α) {u : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖u P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) :
    0 < ‖polymerPartitionFun u (F : Set X)‖ ∧ ∀ x ∈ F,
      (1 - r x) * ‖polymerPartitionFun u ((F.erase x : Finset X) : Set X)‖ ≤
        ‖polymerPartitionFun u (F : Set X)‖ ∧
      ‖polymerPartitionFun u (F : Set X)‖ ≤
        (1 + r x) * ‖polymerPartitionFun u ((F.erase x : Finset X) : Set X)‖ := by
  let Ξ (H : Finset X) : ℝ := ‖polymerPartitionFun u (H : Set X)‖
  suffices hstrong : ∀ m : ℕ, ∀ G : Finset X, G.card ≤ m → 0 < Ξ G ∧ ∀ x ∈ G,
      (1 - r x) * Ξ (G.erase x) ≤ Ξ G ∧ Ξ G ≤ (1 + r x) * Ξ (G.erase x) from hstrong F.card F le_rfl
  intro m; induction m with
  | zero => intro G hG; rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hG)]; simp [Ξ]
  | succ m ih =>
    intro G _; by_cases hGne : G.Nonempty
    · have h1r (z : X) : (1 - r z) * (1 + α z) = 1 := by
        rw [(isDobrushinPair_iff.mp hp z).2]
        field_simp [(by linarith [hp.alpha_nonneg z] : (1 : ℝ) + α z ≠ 0)]; ring
      have h_erase_lt {T : Finset X} (hT : T.card ≤ m) {D : Finset X} :
          D ⊆ T → Ξ (T \ D) ≤ (∏ z ∈ D, (1 + α z)) * Ξ T := by
        induction D using Finset.induction_on with
        | empty => simp
        | @insert z D hz ihD =>
          intro hDT; have h1pz : 0 ≤ 1 + α z := by linarith [hp.alpha_nonneg z]
          have hm := mul_le_mul_of_nonneg_left ((ih (T \ D) ((Finset.card_le_card
            Finset.sdiff_subset).trans hT)).2 z (Finset.mem_sdiff.mpr ⟨hDT (by simp), hz⟩)).1 h1pz
          rw [← mul_assoc, mul_comm (1 + α z), h1r z, one_mul] at hm
          rw [show T \ insert z D = (T \ D).erase z by ext; simp; tauto, Finset.prod_insert hz,
            mul_assoc]
          exact hm.trans (mul_le_mul_of_nonneg_left
            (ihD ((Finset.subset_insert z D).trans hDT)) h1pz)
      have hrat (x : X) (hxG : x ∈ G) :
          (1 - r x) * Ξ (G.erase x) ≤ Ξ G ∧ Ξ G ≤ (1 + r x) * Ξ (G.erase x) := by
        have her_card : (G.erase x).card ≤ m := by have := Finset.card_erase_add_one hxG; lia
        let Px := (polymersInFinset G).filter (fun P ↦ x ∈ P.1)
        let Sx := ∑ P ∈ Px, u P * polymerPartitionFun u ((G \ P.1 : Finset X) : Set X)
        have h1px : 0 < 1 + α x := by linarith [hp.alpha_nonneg x]
        have hSx : ‖Sx‖ ≤ r x * Ξ (G.erase x) := (norm_sum_le _ _).trans <| by
          calc ∑ P ∈ Px, ‖u P * polymerPartitionFun u ((G \ P.1 : Finset X) : Set X)‖
              ≤ ∑ P ∈ Px, ‖u P‖ * ((∏ z ∈ P.1.erase x, (1 + α z)) * Ξ (G.erase x)) :=
                Finset.sum_le_sum fun P hP ↦ by
                  rcases Finset.mem_filter.mp hP with ⟨hPG, hxP⟩; rw [norm_mul]; gcongr
                  simpa only [show G.erase x \ P.1.erase x = G \ P.1 by
                    ext y; by_cases hy : y = x <;> simp [hy, hxP]] using h_erase_lt her_card
                    (Finset.erase_subset_erase x (mem_polymersInFinset.mp hPG))
            _ = (1 + α x)⁻¹ * (∑ P ∈ Px, ‖u P‖ * ∏ z ∈ P.1, (1 + α z)) * Ξ (G.erase x) := by
                rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun P hP ↦ ?_
                rw [← Finset.mul_prod_erase P.1 (fun z ↦ 1 + α z) (Finset.mem_filter.mp hP).2]
                field_simp [h1px.ne']
            _ ≤ r x * Ξ (G.erase x) := by
                rw [(isDobrushinPair_iff.mp hp x).2, div_eq_inv_mul]; gcongr
                exact sum_filter_le_of_hGK hp hGK G x
        have hins := polymerPartitionFun_insert u G x
        have htri : Ξ (G.erase x) ≤ Ξ G + ‖Sx‖ :=
          (congrArg norm (by rw [hins, add_sub_cancel_right])).trans_le (norm_sub_le _ _)
        exact ⟨by linarith, (congrArg norm hins).trans_le ((norm_add_le _ _).trans (by
          nlinarith [norm_nonneg (polymerPartitionFun u ((G.erase x : Finset X) : Set X))]))⟩
      rcases hGne with ⟨x₀, hx₀⟩
      exact ⟨lt_of_lt_of_le (mul_pos (sub_pos.mpr (hp.r_lt_one x₀)) (ih (G.erase x₀)
        (by have := Finset.card_erase_add_one hx₀; lia)).1) (hrat x₀ hx₀).1, hrat⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hGne]; simp [Ξ]

/-- Finite-volume product bounds $\prod_{x \in F} (1 - r(x)) \le |\Xi_F(u)| \le
\prod_{x \in F} (1 + r(x))$ under the Gruber-Kunz condition. -/
theorem polymerPartitionFun_prod_bounds {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {u : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖u P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) :
    ∏ x ∈ F, (1 - r x) ≤ ‖polymerPartitionFun u (F : Set X)‖ ∧
      ‖polymerPartitionFun u (F : Set X)‖ ≤ ∏ x ∈ F, (1 + r x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    have hrat := (polymerPartitionFun_ratio_bounds hp hGK (insert x F)).2 x
      (Finset.mem_insert_self x F)
    rw [Finset.erase_insert hx] at hrat; rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (sub_pos.mpr (hp.r_lt_one x)).le).trans hrat.1,
      hrat.2.trans (mul_le_mul_of_nonneg_left ih.2 (by linarith [hp.r_nonneg x]))⟩
private lemma polymerPartitionFun_ofReal {X : Type*} (v : Polymer X → ℝ) (F : Finset X) :
    polymerPartitionFun (fun P ↦ (v P : ℂ)) (F : Set X) =
      ((∑ p ∈ disjPolys F, ∏ P ∈ p, v P : ℝ) : ℂ) := by
  rw [polymerPartitionFun_eq_sum_disjPolys]; push_cast; rfl
private lemma polymerPartitionFunReal_eq_sum {X : Type*} (v : Polymer X → ℝ) (F : Finset X) :
    polymerPartitionFunReal v (F : Set X) = ∑ p ∈ disjPolys F, ∏ P ∈ p, v P := by
  rw [polymerPartitionFunReal_def, polymerPartitionFun_ofReal, Complex.ofReal_re]
private lemma polymerPartitionFunReal_norm_eq {X : Type*} (v : Polymer X → ℝ) (F : Finset X)
    (hv : 0 ≤ polymerPartitionFunReal v (F : Set X)) : ‖polymerPartitionFun (fun P ↦ (v P : ℂ))
      (F : Set X)‖ = polymerPartitionFunReal v (F : Set X) := by
  rw [polymerPartitionFun_ofReal, ← polymerPartitionFunReal_eq_sum, Complex.norm_real,
    Real.norm_of_nonneg hv]

/-- Real-activity positivity and lower bound at $-|w|$ on finite subsets $F \Subset \mathbb X$:
$0 < \Xi_F(-|w|)$ and $\prod_{x \in F} (1 - r(x)) \le \Xi_F(-|w|)$. -/
theorem polymerPartitionFunReal_neg_norm_pos_and_bounds {X : Type*} {r α : X → ℝ}
    (hp : IsDobrushinPair r α) {w : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) :
    0 < polymerPartitionFunReal (fun P ↦ -‖w P‖) (F : Set X) ∧
      ∏ x ∈ F, (1 - r x) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) (F : Set X) := by
  classical
  let f : ℝ → ℝ := fun t ↦ ∑ p ∈ disjPolys F, ∏ P ∈ p, (t * (-‖w P‖))
  have hf0 : f 0 = 1 := by
    dsimp [f]; rw [Finset.sum_eq_single ∅] <;> simp +contextual [mem_disjPolys, Finset.empty_subset]
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht h0 ↦ by
    have hpos := (polymerPartitionFun_ratio_bounds hp (u := fun P ↦ ((t * (-‖w P‖) : ℝ) : ℂ))
      (hGK_mono hGK (u := fun P ↦ ((t * (-‖w P‖) : ℝ) : ℂ)) fun P ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_norm, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2) F).1
    rw [show polymerPartitionFun (fun P ↦ ((t * (-‖w P‖) : ℝ) : ℂ)) (F : Set X) = 0 by
      rw [polymerPartitionFun_ofReal]; exact congrArg ((↑) : ℝ → ℂ) h0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hf1_pos : 0 < polymerPartitionFunReal (fun P ↦ -‖w P‖) (F : Set X) := by
    rw [polymerPartitionFunReal_eq_sum, show (∑ p ∈ disjPolys F, ∏ P ∈ p, -‖w P‖) = f 1 by simp [f]]
    by_contra hle; push Not at hle; have hcont : Continuous f := by dsimp [f]; fun_prop
    rcases intermediate_value_Icc' zero_le_one hcont.continuousOn
      ⟨(lt_of_le_of_ne hle (hf_ne 1 ⟨zero_le_one, le_rfl⟩)).le, hf0 ▸ zero_le_one⟩ with ⟨t, ht, h⟩
    exact hf_ne t ht h
  exact ⟨hf1_pos, polymerPartitionFunReal_norm_eq _ F hf1_pos.le ▸
    (polymerPartitionFun_prod_bounds hp (hGK_mono hGK fun P ↦ by simp) F).1⟩


/-! ### 3. Polynomial Factorization, Coefficient Matching, and Finite-Volume Mayer Bound -/
private noncomputable def polyConfigsUpTo {X : Type*} [DecidableEq X] (F : Finset X) (N : ℕ) :
    Finset (Polymer X →₀ ℕ) := ((Finset.univ : Finset (polymersInFinset F → Fin (N + 1))).image
  fun f ↦ ∑ P : polymersInFinset F, (f P).1 • diracConfig P.1).filter fun n ↦ configCard n ≤ N
private lemma mem_polyConfigsUpTo {X : Type*} [DecidableEq X] {F : Finset X} {N : ℕ}
    {n : Polymer X →₀ ℕ} :
    n ∈ polyConfigsUpTo F N ↔ IsSupportedOn n (polymersIn (F : Set X)) ∧ configCard n ≤ N := by
  have hap (g : polymersInFinset F → Polymer X →₀ ℕ) (Q : Polymer X) :
      (∑ P, g P) Q = ∑ P, g P Q := by simp
  unfold polyConfigsUpTo; simp only [Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨f, -, rfl⟩, hc⟩; refine ⟨isSupportedOn_polymersIn_finset_iff.mpr fun P hP ↦
      by_contra fun hPn ↦ ?_, hc⟩
    rw [Finsupp.mem_support_iff, hap] at hP; exact hP (Finset.sum_eq_zero fun Q _ ↦ by
      simp [diracConfig_apply_of_ne fun h : Q.1 = P ↦ hPn (h ▸ Q.2)])
  · rintro ⟨hs, hc⟩; refine ⟨⟨fun P ↦ ⟨n P.1, Nat.lt_succ_of_le
      ((single_le_configCard n P.1).trans hc)⟩, Finset.mem_univ _, ?_⟩, hc⟩
    ext Q; rw [hap]; by_cases hQ : Q ∈ polymersInFinset F
    · rw [Finset.sum_eq_single (⟨Q, hQ⟩ : polymersInFinset F)] <;>
        simp +contextual [diracConfig_apply_of_ne, Subtype.ext_iff]
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hQ (isSupportedOn_polymersIn_finset_iff.mp hs h)]
      exact Finset.sum_eq_zero fun R _ ↦ by
        simp [diracConfig_apply_of_ne fun h : R.1 = Q ↦ hQ (h ▸ R.2)]
private noncomputable def finUrsellSum {X : Type*} [DecidableEq X] (F : Finset X)
    (u : Polymer X → ℂ) (m : ℕ) : ℂ := ∑ n ∈ (polyConfigsUpTo F m).filter (fun n ↦
  configCard n = m), configPow u n / (configFactorial n : ℂ) * polymerUrsell n
private lemma finUrsellSum_zero {X : Type*} [DecidableEq X] (F : Finset X) (u : Polymer X → ℂ) :
    finUrsellSum F u 0 = 0 := Finset.sum_eq_zero fun n hn ↦ by
  rw [show n = 0 from Finsupp.ext fun P ↦ Nat.eq_zero_of_le_zero ((single_le_configCard n
    P).trans_eq (Finset.mem_filter.mp hn).2), polymerUrsell_def, ursellFun_zero, mul_zero]
private noncomputable def rootCoeff (s : Multiset ℂ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else -(s.map fun ζ ↦ ζ⁻¹ ^ m / (m : ℂ)).sum
private lemma rootCoeff_series {s : Multiset ℂ} (hs : ∀ ζ ∈ s, 1 < ‖ζ‖) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ rootCoeff s m * t ^ m) (s.map fun ζ ↦ Complex.log (1 - t / ζ)).sum ∧
      Complex.exp (s.map fun ζ ↦ Complex.log (1 - t / ζ)).sum =
        (s.map fun ζ ↦ 1 - t / ζ).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [rootCoeff, hasSum_zero]
  | @cons ζ s ih =>
    have hζ := hs ζ (Multiset.mem_cons_self ζ s)
    have ihs := ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
    have h1sub : 1 - t / ζ ≠ 0 := fun h0 ↦ by
      have heq : ‖t / ζ‖ = ‖(1 : ℂ)‖ := by rw [sub_eq_zero.mp h0]
      rw [norm_one, norm_div, div_eq_one_iff_eq (by positivity : ‖ζ‖ ≠ 0)] at heq; linarith
    have hhas : HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else -(ζ⁻¹ ^ m / (m : ℂ))) * t ^ m)
        (Complex.log (1 - t / ζ)) := by
      have hty := Complex.hasSum_taylorSeries_log (show ‖-t / ζ‖ < 1 by
        rw [norm_div, norm_neg, div_lt_one (zero_lt_one.trans hζ)]; exact ht.trans_lt hζ)
      rw [show 1 + (-t / ζ) = 1 - t / ζ by ring] at hty; refine hty.congr_fun fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm; · simp
      have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m = -1 := by
        rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_add, pow_mul]; norm_num
      have hneg : (-t / ζ) ^ m = (-1 : ℂ) ^ m * (t ^ m * ζ⁻¹ ^ m) := by
        rw [neg_div, neg_eq_neg_one_mul, mul_pow, div_eq_mul_inv, mul_pow]
      simp only [hm, ↓reduceIte]; rw [hneg, show (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) ^ m * (t ^ m *
        ζ⁻¹ ^ m)) / (m : ℂ) = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m) * (t ^ m * ζ⁻¹ ^ m) /
        (m : ℂ) by ring, hsign]; ring
    refine ⟨?_, by rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.prod_cons, Complex.exp_add, Complex.exp_log h1sub, ihs.2]⟩
    simp only [Multiset.map_cons, Multiset.sum_cons]; refine (hhas.add ihs.1).congr_fun fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm <;> simp [rootCoeff, *]; ring
private lemma rootCoeff_bound (s : Multiset ℂ) (hs : ∀ ζ ∈ s, 1 < ‖ζ‖) :
    Summable (fun m : ℕ ↦ ‖rootCoeff s m‖) ∧ ∀ {t : ℂ}, ‖t‖ ≤ 1 →
      ‖∑' m : ℕ, rootCoeff s m * t ^ m‖ ≤ ‖t‖ * ∑' m : ℕ, ‖rootCoeff s m‖ := by
  obtain ⟨R, hR0, hR1, hRs⟩ : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ ζ ∈ s, ‖ζ‖⁻¹ ≤ R := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, le_rfl, zero_lt_one, fun _ h ↦ absurd h (Multiset.notMem_zero _)⟩
    | @cons ζ s ih =>
      obtain ⟨R, hR0, hR1, hRs⟩ := ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
      exact ⟨max ‖ζ‖⁻¹ R, le_max_of_le_right hR0, max_lt (inv_lt_one_of_one_lt₀
        (hs ζ (Multiset.mem_cons_self ζ s))) hR1, fun w hw ↦ (Multiset.mem_cons.mp hw).elim
        (· ▸ le_max_left _ _) fun h ↦ (hRs w h).trans (le_max_right _ _)⟩
  have hcoeff (m : ℕ) : ‖rootCoeff s m‖ ≤ (s.card : ℝ) * R ^ m := by
    by_cases hm : m = 0; · simp [rootCoeff, hm]
    simp only [rootCoeff, hm, ↓reduceIte, norm_neg]
    refine ((norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map])).trans ?_
    refine (Multiset.sum_map_le_sum_map _ _ fun ζ hζ ↦ ?_).trans_eq
      (by rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul])
    rw [Function.comp_apply, norm_div, norm_pow, norm_inv, Complex.norm_natCast]
    exact ((div_le_div_of_nonneg_left (by positivity) zero_lt_one (by
      exact_mod_cast (Nat.pos_of_ne_zero hm : 1 ≤ m))).trans_eq (div_one _)).trans
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (hRs ζ hζ) m)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff
    ((summable_geometric_of_lt_one hR0 hR1).mul_left (s.card : ℝ))
  have hsum_t {t : ℂ} (ht : ‖t‖ ≤ 1) : Summable (fun m : ℕ ↦ ‖rootCoeff s m * t ^ m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)) hsum
  refine ⟨hsum, fun {t} ht ↦ (norm_tsum_le_tsum_norm (hsum_t ht)).trans
    ((Summable.tsum_le_tsum (fun m ↦ ?_) (hsum_t ht) (hsum.mul_left ‖t‖)).trans_eq tsum_mul_left)⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp [rootCoeff]
  rw [norm_mul, norm_pow, mul_comm ‖t‖]; exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (norm_nonneg _) ht (Nat.pos_of_ne_zero hm0)).trans_eq (pow_one _))
    (norm_nonneg _)
private lemma poissonEval_boltzmann_sub_convOne_le {X : Type*} (F : Finset X) (u : Polymer X → ℂ)
    {t : ℂ} (ht : ‖t‖ ≤ 1) : poissonEvalENNReal (fun P ↦ ‖restrictActivity (polymersIn (F : Set X))
      (fun P ↦ t * u P) P‖ₑ) (fun n ↦ ‖polymerBoltzmann n - (convOne n : ℂ)‖ₑ) ≤
      ENNReal.ofReal (‖t‖ * ∑ p ∈ disjPolys F, ∏ P ∈ p, ‖u P‖) := by
  classical
  rw [poissonEvalENNReal_def, tsum_eq_sum (s := ((disjPolys F).erase ∅).image
    (finsetConfig : Finset _ → _)) ?_]
  · rw [Finset.sum_image fun _ _ _ _ heq ↦ by
      simpa [finsetConfig_support_eq] using congrArg Finsupp.support heq]
    refine (Finset.sum_le_sum (g := fun p ↦ ENNReal.ofReal (‖t‖ * ∏ P ∈ p, ‖u P‖)) fun p hp ↦
      ?_).trans ?_
    · obtain ⟨hp_ne, hp_m⟩ := Finset.mem_erase.mp hp; have hpm := mem_disjPolys.mp hp_m
      have hne : finsetConfig p ≠ 0 := fun h0 ↦ hp_ne
        (by simpa [finsetConfig_support_eq] using congrArg Finsupp.support h0)
      have hpb : polymerBoltzmann (finsetConfig p) = 1 := by
        rw [polymerBoltzmann_finsetConfig]; split_ifs with h <;> [rfl; exact absurd hpm.2 h]
      rw [enorm_restrictActivity_poly, configPow_restrict_of_sup
          (isSupportedOn_polymersIn_finset_iff.mpr
            (by simpa [finsetConfig_support_eq] using hpm.1)),
        configPow_finsetConfig, finsetPow_def, configFactorial_eq_one_of_isSimpleConfig
          (isSimpleConfig_finsetConfig p), Nat.cast_one, div_one, hpb, convOne_of_ne_zero hne,
        sub_zero, eNorm_one, mul_one]
      simp_rw [eNorm_mul, ← ofReal_norm, Finset.prod_mul_distrib, Finset.prod_const]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        norm_nonneg _, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one
        (norm_nonneg _) ht (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp_ne))).trans_eq
        (pow_one _)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  · intro n hn; by_cases h0 : n = 0; · subst h0; simp [polymerBoltzmann_def]
    by_cases hgood : IsSimpleConfig n ∧ (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val
    · rw [enorm_restrictActivity_poly, configPow_restrict_of_not_sup (fun hsup ↦ hn <|
        Finset.mem_image.mpr ⟨n.support, Finset.mem_erase.mpr
          ⟨(Finsupp.support_nonempty_iff.mpr h0).ne_empty, mem_disjPolys.mpr
            ⟨isSupportedOn_polymersIn_finset_iff.mp hsup, hgood.2⟩⟩,
          (eq_finsetConfig_of_isSimpleConfig hgood.1).symm⟩), ENNReal.zero_div, zero_mul]
    · rw [polymerBoltzmann_eq_ite]; simp [hgood, convOne_of_ne_zero h0]
private lemma poissonEval_ursell_eq_tsum_finUrsellSum {X : Type*} [DecidableEq X] (F : Finset X)
    (u : Polymer X → ℂ) (t : ℂ) (hsum : Summable (fun n : Polymer X →₀ ℕ ↦
      configPow (restrictActivity (polymersIn (F : Set X)) (fun P ↦ t * u P)) n /
        (configFactorial n : ℂ) * polymerUrsell n)) :
    Summable (fun m : ℕ ↦ ‖finUrsellSum F u m * t ^ m‖) ∧
      poissonEval (restrictActivity (polymersIn (F : Set X)) (fun P ↦ t * u P)) polymerUrsell =
        ∑' m : ℕ, finUrsellSum F u m * t ^ m := by
  let z := restrictActivity (polymersIn (F : Set X)) (fun P ↦ t * u P)
  let φ : (Polymer X →₀ ℕ) → ℂ := fun n ↦ configPow z n / (configFactorial n : ℂ) * polymerUrsell n
  let fib (m : ℕ) := (polyConfigsUpTo F m).filter (fun n ↦ configCard n = m)
  let e : (Σ m : ℕ, {n // n ∈ fib m}) ≃
      ↥{n : Polymer X →₀ ℕ | IsSupportedOn n (polymersIn (F : Set X))} :=
    ⟨fun p ↦ ⟨p.2.1, (mem_polyConfigsUpTo.mp (Finset.mem_filter.mp p.2.2).1).1⟩,
     fun n ↦ ⟨configCard n.1, ⟨n.1, Finset.mem_filter.mpr ⟨mem_polyConfigsUpTo.mpr
       ⟨n.2, le_rfl⟩, rfl⟩⟩⟩,
     fun ⟨_, ⟨_, hn⟩⟩ ↦ by obtain ⟨_, hm⟩ := Finset.mem_filter.mp hn; cases hm; rfl, fun _ ↦ rfl⟩
  have hφ_sig : Summable (fun p : Σ m : ℕ, {n // n ∈ fib m} ↦ φ (e p).1) :=
    (e.summable_iff).mpr (hsum.subtype _)
  have hterm (m : ℕ) : ∑ n ∈ fib m, φ n = finUrsellSum F u m * t ^ m := by
    rw [finUrsellSum, Finset.sum_mul]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [φ, z, configPow_restrict_of_sup (mem_polyConfigsUpTo.mp
      (Finset.mem_filter.mp hn).1).1, configPow_smul, (Finset.mem_filter.mp hn).2]; ring
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
    rw [← hterm m]; exact (norm_sum_le _ _).trans_eq
      (Finset.tsum_subtype' (fib m) (fun n ↦ ‖φ n‖)).symm) ((e.summable_iff).mpr
        ((summable_norm_iff.mpr hsum).subtype _)).sigma, ?_⟩
  rw [poissonEval_def, show (fun n : Polymer X →₀ ℕ ↦ configPow z n / (configFactorial n : ℂ) *
      polymerUrsell n) = φ from rfl, ← tsum_subtype_eq_of_support_subset (s := {n | IsSupportedOn n
      (polymersIn (F : Set X))}) fun n hn ↦ by
    by_contra hns; exact hn (by simp [z, configPow_restrict_of_not_sup hns])]
  rw [← e.tsum_eq, hφ_sig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr fun m ↦ by
    change ∑' c : (fib m : Set (Polymer X →₀ ℕ)), φ c.1 = _
    rw [Finset.tsum_subtype' (fib m) φ, hterm m]
private lemma complex_exp_injOn_half_pi {x y : ℂ} (hx : ‖x‖ ≤ Real.pi / 2)
    (hy : ‖y‖ ≤ Real.pi / 2) (hexp : Complex.exp x = Complex.exp y) : x = y := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hsub := congrArg norm
    (by linear_combination -hk : (k : ℂ) * (2 * Real.pi * Complex.I) = x - y)
  simp only [norm_mul, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_of_nonneg Real.pi_pos.le] at hsub
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast lt_of_mul_lt_mul_right (hsub.symm ▸
    (norm_sub_le x y).trans_lt ((add_le_add hx hy).trans_lt (by linarith [Real.pi_pos])) :
    |(k : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi)) (by linarith [Real.pi_pos]))
  simpa [hk0] using hk
private lemma coeff_eq_of_tsum_eq (a d : ℕ → ℂ) (ha0 : a 0 = 0) (hd0 : d 0 = 0) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsa : Summable fun j ↦ ‖a j‖)
    (hsd : Summable fun j ↦ ‖d j * (δ : ℂ) ^ j‖) (heq : ∀ t : ℝ, 0 < t → t ≤ δ →
      ∑' j : ℕ, a j * (t : ℂ) ^ j = ∑' j : ℕ, d j * (t : ℂ) ^ j) : ∀ m : ℕ, a m = d m := by
  have nr {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : ‖(x : ℂ) ^ j‖ = x ^ j := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
  let c : ℕ → ℂ := fun j ↦ a j - d j
  have hsc : Summable fun j ↦ ‖c j‖ * δ ^ j := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ (mul_le_mul_of_nonneg_right (norm_sub_le (a j) (d j)) (pow_nonneg hδ.le j)).trans_eq
      (add_mul _ _ _)) ((hsa.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hδ.le hδ1)).add
      (hsd.congr fun j ↦ by rw [norm_mul, nr hδ.le]))
  suffices ∀ m : ℕ, c m = 0 from fun m ↦ sub_eq_zero.mp (this m)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | _; · simp [c, ha0, hd0]
    have hK_sum : Summable (fun j : ℕ ↦ ‖c (j + (m + 1))‖ * δ ^ j) :=
      (((summable_nat_add_iff (m + 1)).mpr hsc).mul_left (δ ^ (m + 1))⁻¹).congr fun j ↦ by
        rw [pow_add]; field_simp [pow_ne_zero (m + 1) hδ.ne']; ring
    let K := ∑' j : ℕ, ‖c (j + (m + 1))‖ * δ ^ j
    have hK0 : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
    by_contra hne; let ε := ‖c m‖; have hε : 0 < ε := norm_pos_iff.mpr hne
    let t := min δ (ε / (2 * (K + 1)))
    have ht0 : 0 < t := lt_min hδ (by positivity); have htδ : t ≤ δ := min_le_left _ _
    have hsa_t : Summable fun j ↦ a j * (t : ℂ) ^ j := hsa.of_norm_bounded fun j ↦ by
      rw [norm_mul, nr ht0.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le (htδ.trans hδ1))
    have hsd_t : Summable fun j ↦ d j * (t : ℂ) ^ j := hsd.of_norm_bounded fun j ↦ by
      rw [norm_mul, nr ht0.le, norm_mul, nr hδ.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htδ j) (norm_nonneg _)
    have hdiff : Summable (fun j ↦ c j * (t : ℂ) ^ j) :=
      (hsa_t.sub hsd_t).congr fun j ↦ (sub_mul (a j) (d j) ((t : ℂ) ^ j)).symm
    have h0 : ∑' j : ℕ, c j * (t : ℂ) ^ j = 0 := by
      simp_rw [show ∀ j, c j * (t : ℂ) ^ j = a j * (t : ℂ) ^ j - d j * (t : ℂ) ^ j from
        fun j ↦ sub_mul _ _ _]; rw [hsa_t.tsum_sub hsd_t, heq t ht0 htδ, sub_self]
    rw [← hdiff.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ, Finset.sum_eq_zero
      (fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), zero_mul]), zero_add] at h0
    have hsum_tn := (summable_nat_add_iff (m + 1)).mpr hdiff.norm
    have hbd : ε * t ^ m ≤ t ^ (m + 1) * K := by
      refine (show ε * t ^ m = ‖c m * (t : ℂ) ^ m‖ by rw [norm_mul, nr ht0.le]).trans_le ?_
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      refine (norm_tsum_le_tsum_norm hsum_tn).trans ((Summable.tsum_le_tsum (fun j ↦ ?_)
        hsum_tn (hK_sum.mul_left _)).trans_eq tsum_mul_left)
      rw [norm_mul, nr ht0.le, pow_add]; exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le htδ j) (pow_nonneg ht0.le _))
        (norm_nonneg _)).trans_eq (by ring)
    rw [pow_succ, mul_assoc (t ^ m), mul_comm (t ^ m)] at hbd
    have hε_le := le_of_mul_le_mul_right hbd (pow_pos ht0 m)
    have hlt : t * K < ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hK0).trans_lt (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith); linarith
private lemma convExp_polymerUrsell {X : Type*} :
    convExp (polymerUrsell (X := X)) = polymerBoltzmann := by
  ext n; rw [polymerBoltzmann_def, boltzmannFactor_eq_convExp_ursellFun]
  exact congrArg (convExp · n) (funext polymerUrsell_def)
private lemma finset_log_coeff_eq {X : Type*} [DecidableEq X] {r α : X → ℝ}
    (hp : IsDobrushinPair r α) {u : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖u P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) : Summable (finUrsellSum F u) ∧
      polymerPartitionFun u (F : Set X) = Complex.exp (∑' m : ℕ, finUrsellSum F u m) := by
  let Q : Polynomial ℂ := ∑ p ∈ disjPolys F, Polynomial.C (∏ P ∈ p, u P) * Polynomial.X ^ p.card
  have hQ_eval (t : ℂ) : Q.eval t = polymerPartitionFun (fun P ↦ t * u P) (F : Set X) := by
    rw [polymerPartitionFun_eq_sum_disjPolys, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.prod_mul_distrib, Finset.prod_const]; ring
  have hQ0 : Q.coeff 0 = 1 := by
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single ∅]; · simp
    · intro p _ hpne; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      simp [show (0 : ℕ) ≠ p.card from fun h ↦ hpne (Finset.card_eq_zero.mp h.symm)]
    · exact fun hnot ↦ absurd (mem_disjPolys.mpr ⟨Finset.empty_subset _, by simp⟩) hnot
  have hQ_fact (t : ℂ) : Q.eval t = (Q.roots.map fun ζ ↦ 1 - t / ζ).prod := by
    (conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_coeff_zero_eq_one hQ0])
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ by
      simp [div_eq_mul_inv, mul_comm t])
  have hroots : ∀ ζ ∈ Q.roots, 1 < ‖ζ‖ := fun ζ hζ ↦ by_contra fun hle ↦ by
    have hpos := hQ_eval ζ ▸ lt_of_lt_of_le (Finset.prod_pos fun x _ ↦
      sub_pos.mpr (hp.r_lt_one x)) (polymerPartitionFun_prod_bounds hp (hGK_mono hGK fun P ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (not_lt.mp hle)) F).1
    rw [((Polynomial.mem_roots fun h0 ↦ by simp [h0] at hQ0).mp hζ).eq_zero, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hQ_exp {t : ℂ} (ht : ‖t‖ ≤ 1) := by
    have hrc := rootCoeff_series hroots ht
    exact show polymerPartitionFun (fun P ↦ t * u P) (F : Set X) =
      Complex.exp (∑' m : ℕ, rootCoeff Q.roots m * t ^ m) by
        rw [← hQ_eval, hQ_fact t, ← hrc.2, hrc.1.tsum_eq]
  obtain ⟨hsum_a, ha_bd⟩ := rootCoeff_bound Q.roots hroots
  let C := ∑' m : ℕ, ‖rootCoeff Q.roots m‖; let B := ∑ p ∈ disjPolys F, ∏ P ∈ p, ‖u P‖
  let η : ℝ := 1 - Real.exp (-Real.pi / 2)
  have hη : 0 < η := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hC : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
  let δ := min 1 (min (η / (1 + B)) ((Real.pi / 2) / (1 + C)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (div_pos hη (by positivity))
    (div_pos (by linarith [Real.pi_pos]) (by positivity)))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδB : δ * (1 + B) ≤ η :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδC : δ * (1 + C) ≤ Real.pi / 2 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hseries_eq {t : ℂ} (htδ : ‖t‖ ≤ δ) := by
    have ht1 : ‖t‖ ≤ 1 := htδ.trans hδ_le1
    let zt := restrictActivity (polymersIn (F : Set X)) (fun P ↦ t * u P)
    let pe := poissonEvalENNReal (fun P ↦ ‖zt P‖ₑ) (fun n ↦
      ‖((polymerBoltzmann : (Polymer X →₀ ℕ) → ℂ) - (convOne : (Polymer X →₀ ℕ) → ℂ)) n‖ₑ)
    have hsub_le : pe ≤ ENNReal.ofReal η :=
      (poissonEval_boltzmann_sub_convOne_le F u ht1).trans (ENNReal.ofReal_le_ofReal (by
        nlinarith [norm_nonneg t]))
    have hlog := poissonEval_convLog (z := zt) (h := polymerBoltzmann)
      (hsub_le.trans_lt (ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 (Real.exp_pos _))))
    rw [show convLog (polymerBoltzmann : (Polymer X →₀ ℕ) → ℂ) = polymerUrsell from by
      ext n; rw [polymerUrsell_def, ursellFun_def, condUrsell_apply]; congr 1; ext k
      exact (polymerBoltzmann_def k).trans (boltzmannFactor_def polymerPotential k)] at hlog
    obtain ⟨hsum_d, hpe_eq⟩ := poissonEval_ursell_eq_tsum_finUrsellSum F u t hlog.2.2.1
    have hce := poissonEval_convExp (z := zt) (g := polymerUrsell)
      (by simp [polymerUrsell_def]) hlog.2.1
    rw [convExp_polymerUrsell] at hce
    have hnorm_a := (ha_bd ht1).trans (show ‖t‖ * C ≤ Real.pi / 2 by nlinarith [norm_nonneg t])
    have hnorm_d : ‖∑' m : ℕ, finUrsellSum F u m * t ^ m‖ ≤ Real.pi / 2 := by
      have htoR := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le).trans_eq
        (ENNReal.toReal_ofReal hη.le)
      have hlg := Real.log_le_log (Real.exp_pos _)
        (show Real.exp (-Real.pi / 2) ≤ 1 - pe.toReal by dsimp [η] at htoR; linarith)
      rw [Real.log_exp] at hlg; refine (ENNReal.ofReal_le_ofReal_iff (by
        linarith [Real.pi_pos])).mp (by rw [ofReal_norm, ← hpe_eq]; exact
          (norm_poissonEval_le _ _).trans (hlog.1.trans (ENNReal.ofReal_le_ofReal (by linarith))))
    exact show Summable (fun m : ℕ ↦ ‖finUrsellSum F u m * t ^ m‖) ∧
        ∑' m : ℕ, rootCoeff Q.roots m * t ^ m = ∑' m : ℕ, finUrsellSum F u m * t ^ m from
      ⟨hsum_d, complex_exp_injOn_half_pi hnorm_a hnorm_d
        ((hQ_exp ht1).symm.trans (by rw [polymerPartitionFun_eq_pe, hce.2.2, hpe_eq]))⟩
  have hmatch := coeff_eq_of_tsum_eq (rootCoeff Q.roots) (finUrsellSum F u)
    (by simp [rootCoeff]) (finUrsellSum_zero F u) hδ hδ_le1 hsum_a
    (hseries_eq (by rw [Complex.norm_real, Real.norm_of_nonneg hδ.le])).1
    fun t ht0 htδ ↦ (hseries_eq (by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le])).2
  exact ⟨((rootCoeff_series hroots (by simp : ‖(1 : ℂ)‖ ≤ 1)).1.congr_fun fun m ↦ by
      simp [hmatch m]).summable,
    by simpa only [one_mul, one_pow, mul_one, hmatch] using hQ_exp (by simp : ‖(1 : ℂ)‖ ≤ 1)⟩
private lemma neg_norm_ursellTerm_eq {X : Type*} (w : Polymer X → ℂ) (n : Polymer X →₀ ℕ) :
    configPow (fun P ↦ -(‖w P‖ : ℂ)) n / (configFactorial n : ℂ) * polymerUrsell n =
      -((absTerm w (fun n ↦ ‖polymerUrsell n‖) n : ℝ) : ℂ) := by
  rw [absTerm]; rcases eq_or_ne n 0 with rfl | hn; · simp [polymerUrsell_def]
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hn
  have : Nonempty (ConfigIdx n) :=
    ⟨⟨⟨P, hP⟩, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)⟩⟩⟩
  have hcpos : 1 ≤ configCard n := Nat.succ_le_of_lt (lt_of_lt_of_le
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)) (single_le_configCard n P))
  have hurs : polymerUrsell n = (-1 : ℂ) ^ (configCard n - 1) * (‖polymerUrsell n‖ : ℂ) := by
    conv_lhs => rw [polymerUrsell_def, ← tupleConfig_configTuple n,
      ursellFun_tupleConfig_eq_clusterUrsellTuple,
      clusterUrsellTuple_polymerPotential_eq_alternating_norm, card_configIdx,
      ← ursellFun_tupleConfig_eq_clusterUrsellTuple, tupleConfig_configTuple, ← polymerUrsell_def]
  have hpow : configPow (fun P ↦ -(‖w P‖ : ℂ)) n =
      (-1 : ℂ) ^ configCard n * ((configPow (fun P ↦ ‖w P‖) n : ℝ) : ℂ) := by
    rw [show (fun P ↦ -(‖w P‖ : ℂ)) = fun P ↦ (-1 : ℂ) * (‖w P‖ : ℂ) from
      funext fun _ ↦ by simp, configPow_smul, configPow_ofReal]
  have hsign : (-1 : ℂ) ^ configCard n * (-1 : ℂ) ^ (configCard n - 1) = -1 := by
    rw [← pow_add, show configCard n + (configCard n - 1) = 2 * (configCard n - 1) + 1 by lia,
      pow_add, pow_mul]; norm_num
  (conv_lhs => rw [hpow, hurs]); push_cast; linear_combination
    (↑(configPow (fun P ↦ ‖w P‖) n) / ↑(configFactorial n) * ↑‖polymerUrsell n‖) * hsign
private lemma finset_ursell_norm_sum_le {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ} (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (F : Finset X) (S : Finset (Polymer X →₀ ℕ))
    (hS : ∀ n ∈ S, IsSupportedOn n (polymersIn (F : Set X))) :
    ∑ n ∈ S, absTerm w (fun n ↦ ‖polymerUrsell n‖) n ≤ ∑ x ∈ F, (-Real.log (1 - r x)) := by
  classical
  let g := absTerm w (fun n ↦ ‖polymerUrsell n‖); let u_neg : Polymer X → ℂ := fun P ↦ -(‖w P‖ : ℂ)
  obtain ⟨hsum_u, hexp_u⟩ := finset_log_coeff_eq hp (u := u_neg)
    (by simpa only [u_neg, eNorm_neg, enorm_ofReal_norm] using hGK) F
  have hcoeff (m : ℕ) : (finUrsellSum F u_neg m).im = 0 ∧ -(finUrsellSum F u_neg m).re =
      ∑ n ∈ (polyConfigsUpTo F m).filter (fun n ↦ configCard n = m), g n := by
    rw [finUrsellSum]; simp_rw [u_neg, neg_norm_ursellTerm_eq w, Finset.sum_neg_distrib]
    exact ⟨by simp, by dsimp [g]; simp⟩
  have him : (∑' m : ℕ, finUrsellSum F u_neg m).im = 0 := by
    rw [Complex.im_tsum hsum_u, show (fun m ↦ (finUrsellSum F u_neg m).im) = fun _ ↦ 0 from
      funext fun m ↦ (hcoeff m).1, tsum_zero]
  have htsum_re_le : ∑' m : ℕ, -(finUrsellSum F u_neg m).re ≤ ∑ x ∈ F, (-Real.log (1 - r x)) := by
    have hle := Real.log_le_log (Finset.prod_pos fun x _ ↦ sub_pos.mpr (hp.r_lt_one x))
      ((polymerPartitionFunReal_neg_norm_pos_and_bounds hp hGK F).2.trans_eq (by
        rw [polymerPartitionFunReal_def, show (fun P ↦ ((-‖w P‖ : ℝ) : ℂ)) = u_neg from funext
          fun P ↦ Complex.ofReal_neg _, hexp_u, Complex.exp_re, him, Real.cos_zero, mul_one]))
    rw [Real.log_exp, Real.log_prod fun x _ ↦ (sub_pos.mpr (hp.r_lt_one x)).ne'] at hle
    rw [tsum_neg, ← Complex.re_tsum hsum_u, Finset.sum_neg_distrib]; linarith
  let M := S.sup configCard
  have hpart_eq : ∑ n ∈ polyConfigsUpTo F M, g n =
      ∑ m ∈ Finset.range (M + 1), -(finUrsellSum F u_neg m).re := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := polyConfigsUpTo F M) (g := configCard)
      (t := Finset.range (M + 1)) fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_polyConfigsUpTo.mp hn).2)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [(hcoeff m).2]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_filter, mem_polyConfigsUpTo]
    exact ⟨fun ⟨⟨hs, _⟩, hc⟩ ↦ ⟨⟨hs, hc.le⟩, hc⟩, fun ⟨⟨hs, _⟩, hc⟩ ↦
      ⟨⟨hs, hc.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, hc⟩⟩
  have hsum_neg_re : Summable (fun m : ℕ ↦ -(finUrsellSum F u_neg m).re) :=
    (Complex.reCLM.summable hsum_u).neg.congr fun m ↦ by simp
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦
    mem_polyConfigsUpTo.mpr ⟨hS n hn, Finset.le_sup hn⟩) fun n _ _ ↦
      absTerm_nonneg (norm_nonneg (polymerUrsell n))).trans
    (hpart_eq.trans_le ((hsum_neg_re.sum_le_tsum (Finset.range (M + 1)) fun m _ ↦ by
      rw [(hcoeff m).2]; exact Finset.sum_nonneg fun n _ ↦
        absTerm_nonneg (norm_nonneg (polymerUrsell n))).trans htsum_re_le))

/-! ### 4. Passage to Arbitrary $r$-Finite Reference Volumes (Proposition 5.2) -/
private lemma ofReal_poissonUrsellTerm {X : Type*} (w : Polymer X → ℂ) (c : (Polymer X →₀ ℕ) → ℝ)
    (n : Polymer X →₀ ℕ) : ENNReal.ofReal (absTerm w c n) =
      configPow (fun P ↦ ‖w P‖ₑ) n / (configFactorial n : ℝ≥0∞) * ENNReal.ofReal (c n) := by
  rw [absTerm, ENNReal.ofReal_mul (div_nonneg (configPow_norm_nonneg w n) (Nat.cast_nonneg _)),
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (configFactorial_pos n)), ENNReal.ofReal_natCast,
    configPow_def, configPow_def, Finsupp.prod, Finsupp.prod, ENNReal.ofReal_prod_of_nonneg
      fun _ _ ↦ pow_nonneg (norm_nonneg _) _]
  congr 2; exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
private noncomputable def cfgSupp {X : Type*} [DecidableEq X] (S : Finset (Polymer X →₀ ℕ)) :
    Finset X := S.biUnion fun n ↦ n.support.biUnion (·.1)
private lemma biUnion_polymers_subset {X : Type*} [DecidableEq X] (S : Finset (Polymer X →₀ ℕ))
    {Λ : Set X} (hS : ∀ n ∈ S, IsSupportedOn n (polymersIn Λ)) :
    (cfgSupp S : Set X) ⊆ Λ ∧ ∀ n ∈ S, IsSupportedOn n (polymersIn (cfgSupp S : Set X)) :=
  ⟨fun _ hx ↦ let ⟨n, hn, hx'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    let ⟨P, hPn, hxP⟩ := Finset.mem_biUnion.mp hx'
    mem_polymersIn.mp (isSupportedOn_iff.mp (hS n hn) P (Finsupp.mem_support_iff.mp hPn)) hxP,
  fun n hn ↦ isSupportedOn_iff.mpr fun P hPn ↦ mem_polymersIn.mpr fun _ hxP ↦ Finset.mem_coe.mpr
    (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_biUnion.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hPn, hxP⟩⟩)⟩
private lemma enorm_poisson_tsum_of_real {X : Type*} (w : Polymer X → ℂ) (Λ : Set X)
    {c : (Polymer X →₀ ℕ) → ℂ} (f : (Polymer X →₀ ℕ) → ℝ) {g : (Polymer X →₀ ℕ) → ℝ}
    (hg0 : ∀ n, 0 ≤ g n) (hsup : ∀ n, IsSupportedOn n (polymersIn Λ) → g n = absTerm w f n)
    (hnsup : ∀ n, ¬ IsSupportedOn n (polymersIn Λ) → g n = 0) (hc : ∀ n, ‖c n‖ = f n)
    (hsum : Summable g) :
    poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ) (fun n ↦ ‖c n‖ₑ) =
      ENNReal.ofReal (∑' n : Polymer X →₀ ℕ, g n) := by
  rw [ENNReal.ofReal_tsum_of_nonneg hg0 hsum, poissonEvalENNReal_def]
  refine tsum_congr fun n ↦ ?_; by_cases h : IsSupportedOn n (polymersIn Λ)
  · rw [hsup n h, configPow_restrict_of_sup h, ofReal_poissonUrsellTerm w f n, ← hc n, ofReal_norm]
  · simp [hnsup n h, configPow_restrict_of_not_sup h]
private lemma poissonEvalENNReal_polymersIn_ursell_le {X : Type*} {r α : X → ℝ}
    (hp : IsDobrushinPair r α) {w : Polymer X → ℂ}
    (hGK : ∀ y : X, ∑' P : {P : Polymer X // y ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α y))
    (Λ : Set X) : poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
      (fun n ↦ ‖polymerUrsell n‖ₑ) ≤ ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) := by
  classical
  rw [poissonEvalENNReal_def, tsum_eq_iSup_sum]; refine iSup_le fun S ↦ ?_
  let S_Λ := S.filter (fun n ↦ IsSupportedOn n (polymersIn Λ))
  obtain ⟨hF_sub, hS_sup⟩ := biUnion_polymers_subset S_Λ fun _ hn ↦ (Finset.mem_filter.mp hn).2
  rw [← Finset.sum_filter_of_ne (p := fun n ↦ IsSupportedOn n (polymersIn Λ)) fun n _ hnz ↦
    by_contra fun hns ↦ hnz (by rw [configPow_restrict_of_not_sup hns, ENNReal.zero_div, zero_mul])]
  refine (Finset.sum_le_sum (g := fun n ↦ ENNReal.ofReal (absTerm w (fun n ↦ ‖polymerUrsell n‖)
    n)) fun n hn ↦ le_of_eq (by rw [configPow_restrict_of_sup (Finset.mem_filter.mp hn).2,
      ofReal_poissonUrsellTerm w _ n, ofReal_norm])).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ absTerm_nonneg (norm_nonneg (polymerUrsell _))]
  refine (ENNReal.ofReal_le_ofReal (finset_ursell_norm_sum_le hp hGK _ S_Λ hS_sup)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ neg_nonneg.mpr
    (Real.log_nonpos (sub_pos.mpr (hp.r_lt_one x)).le (by linarith [hp.r_nonneg x]))]
  let FΛ : Finset Λ := (cfgSupp S_Λ).attach.map ⟨fun (x : {x // x ∈ cfgSupp S_Λ}) ↦
    ⟨x.1, hF_sub x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun y : Λ ↦ y.1) h)⟩
  exact (show ∑ x ∈ cfgSupp S_Λ, ENNReal.ofReal (-Real.log (1 - r x)) = ∑ x ∈ FΛ,
    ENNReal.ofReal (-Real.log (1 - r x.1)) by
      rw [Finset.sum_map, ← Finset.sum_attach (cfgSupp S_Λ)]; rfl).trans_le (sum_le_tsum FΛ)
private lemma gruber_kunz_conv {X : Type*} {w : Polymer X → ℂ} {Λ : Set X}
    (hursell_fin : poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
      (fun n ↦ ‖polymerUrsell n‖ₑ) < ⊤) {v : Polymer X → ℂ} (hv : ∀ P, ‖v P‖ = ‖w P‖) :
    Summable (fun n : Polymer X →₀ ℕ ↦ configPow (restrictActivity (polymersIn Λ) v) n /
        (configFactorial n : ℂ) * polymerBoltzmann n) ∧
      Summable (fun n : Polymer X →₀ ℕ ↦ configPow (restrictActivity (polymersIn Λ) v) n /
        (configFactorial n : ℂ) * polymerUrsell n) ∧
      polymerPartitionFun v Λ = Complex.exp (polymerMayerSeries v Λ) := by
  have hfin_v : poissonEvalENNReal (fun P ↦ ‖restrictActivity (polymersIn Λ) v P‖ₑ)
      (fun n ↦ ‖polymerUrsell n‖ₑ) < ⊤ := by
    rwa [enorm_restrictActivity_poly, show (fun P ↦ ‖v P‖ₑ) = fun P ↦ ‖w P‖ₑ from
      funext fun P ↦ by simp [← ofReal_norm, hv P]]
  have hce := poissonEval_convExp (z := restrictActivity (polymersIn Λ) v)
    (g := polymerUrsell) (by simp [polymerUrsell_def]) hfin_v
  rw [convExp_polymerUrsell, ← polymerPartitionFun_eq_pe, ← polymerMayerSeries_eq_pe] at hce
  exact ⟨hce.2.1, summable_poissonEval hfin_v, hce.2.2⟩

/-- Absolute summability of the polymer partition and Mayer series on every $r$-finite volume under
the Gruber-Kunz condition. -/
theorem gruber_kunz_summable {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    Summable (fun n : Polymer X →₀ ℕ ↦ configPow (restrictActivity (polymersIn Λ) w) n /
        (configFactorial n : ℂ) * polymerBoltzmann n) ∧
      Summable (fun n : Polymer X →₀ ℕ ↦ configPow (restrictActivity (polymersIn Λ) w) n /
        (configFactorial n : ℂ) * polymerUrsell n) := by
  obtain ⟨hbw, huw, _⟩ := gruber_kunz_conv ((poissonEvalENNReal_polymersIn_ursell_le hp hGK
    Λ).trans_lt hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top) (v := w) fun _ ↦ rfl
  exact ⟨hbw, huw⟩

/-- Proposition 5.2 (Gruber-Kunz criterion): if $\sum_{P \ni x} |w(P)| (1 + \alpha)^P \le
\alpha(x)$ for all $x \in \mathbb X$, then on every $r$-finite reference volume $\Lambda \subseteq
\mathbb X$:
1. $0 < (1 - r)^\Lambda \le \Xi_\Lambda(-|w|) \le |\Xi_\Lambda(w)| \le \Xi_\Lambda(|w|) \le
   (1 + r)^\Lambda < \infty$;
2. $|\Omega_\Lambda(w)| \le \pi^{|w| \mathbf 1_{\mathbb P(\Lambda)}}[|\varphi_{\mathbb P}|] =
   -\Omega_\Lambda(-|w|) \le -\log(1 - r)[\Lambda] < \infty$;
3. $\Xi_\Lambda(w) = \exp(\Omega_\Lambda(w)) \ne 0$. -/
theorem gruber_kunz {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α) {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    (0 < ∏' x : Λ, (1 - r x.1) ∧
      ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
      ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
      ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
    (‖polymerMayerSeries w Λ‖ₑ ≤ poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
      poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) =
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
      ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
      ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
    (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
      polymerPartitionFun w Λ ≠ 0) := by
  classical
  have hursell_le := poissonEvalENNReal_polymersIn_ursell_le hp hGK Λ
  have hursell_fin := hursell_le.trans_lt hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top
  obtain ⟨_, _, hexp_w⟩ := gruber_kunz_conv hursell_fin (v := w) fun _ ↦ rfl
  obtain ⟨_, hsum_uneg, hexp_neg⟩ :=
    gruber_kunz_conv hursell_fin (v := fun P ↦ -(‖w P‖ : ℂ)) (by simp)
  obtain ⟨hsum_bpos, _, _⟩ := gruber_kunz_conv hursell_fin (v := fun P ↦ (‖w P‖ : ℂ)) (by simp)
  let fU : (Polymer X →₀ ℕ) → ℝ := fun n ↦
    if IsSupportedOn n (polymersIn Λ) then absTerm w (fun n ↦ ‖polymerUrsell n‖) n else 0
  have hfU_nn : ∀ n, 0 ≤ fU n := fun n ↦ by
    dsimp [fU]; split_ifs <;> [exact absTerm_nonneg (norm_nonneg _); exact le_rfl]
  have hneg_term (n : Polymer X →₀ ℕ) : configPow (restrictActivity (polymersIn Λ)
      fun P ↦ -(‖w P‖ : ℂ)) n / (configFactorial n : ℂ) * polymerUrsell n = -(fU n : ℂ) := by
    by_cases h : IsSupportedOn n (polymersIn Λ)
    · simp only [fU, h, ↓reduceIte, configPow_restrict_of_sup h, neg_norm_ursellTerm_eq]
    · simp [fU, h, configPow_restrict_of_not_sup h]
  have hΩneg_neg_re : -polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ = ∑' n, fU n := by
    rw [polymerMayerSeriesReal_def, polymerMayerSeries_eq_pe, poissonEval_def]
    simp_rw [Complex.ofReal_neg]; rw [Complex.re_tsum hsum_uneg, ← tsum_neg]
    exact tsum_congr fun n ↦ by simp [hneg_term n]
  have hΩ_enn_eq := hΩneg_neg_re ▸ enorm_poisson_tsum_of_real w Λ (fun n ↦ ‖polymerUrsell n‖) hfU_nn
    (fun _ h ↦ by simp [fU, h]) (fun _ h ↦ by simp [fU, h]) (fun _ ↦ rfl)
    ((Complex.reCLM.summable hsum_uneg.neg).congr fun n ↦ by simp [hneg_term n])
  have hΩ_norm_enn : ‖polymerMayerSeries w Λ‖ₑ ≤ poissonEvalENNReal
      (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ) (fun n ↦ ‖polymerUrsell n‖ₑ) := by
    rw [polymerMayerSeries_eq_pe, ← enorm_restrictActivity_poly Λ w]; exact norm_poissonEval_le _ _
  have hΞneg_exp : polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ =
      Real.exp (polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) := by
    rw [polymerPartitionFunReal_def, polymerMayerSeriesReal_def]; simp_rw [Complex.ofReal_neg]
    rw [hexp_neg, Complex.exp_re, polymerMayerSeries_eq_pe, poissonEval_def,
      Complex.im_tsum hsum_uneg]; simp [hneg_term]
  have hsub_le_Ξneg : ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ := by
    have hlog_nn : ∀ x : Λ, 0 ≤ -Real.log (1 - r x.1) := fun x ↦ neg_nonneg.mpr
      (Real.log_nonpos (sub_pos.mpr (hp.r_lt_one x.1)).le (by linarith [hp.r_nonneg x.1]))
    have hreal_le := (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hlog_nn)).mp <|
      (ENNReal.ofReal_tsum_of_nonneg hlog_nn hΛ.summable_neg_log_one_sub).symm ▸
        hΩ_enn_eq.symm.trans_le hursell_le
    rw [tsum_neg] at hreal_le
    rw [hΛ.tprod_one_sub_eq_exp_tsum_log fun x _ ↦ hp.r_lt_one x, hΞneg_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hΞneg_le_norm : polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ := by
    have hΩ_le : ‖polymerMayerSeries w Λ‖ ≤ -polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ :=
      (ENNReal.ofReal_le_ofReal_iff (hΩneg_neg_re ▸ tsum_nonneg hfU_nn)).mp
        (by rw [ofReal_norm]; exact hΩ_norm_enn.trans_eq hΩ_enn_eq)
    have hre_ge := (abs_le.mp (Complex.abs_re_le_norm (polymerMayerSeries w Λ))).1
    rw [hΞneg_exp, hexp_w, Complex.norm_exp]; exact Real.exp_le_exp.mpr (by linarith)
  have hb_eq (n : Polymer X →₀ ℕ) :
      polymerBoltzmann n = ((polymerBoltzmann n).re : ℂ) ∧ 0 ≤ (polymerBoltzmann n).re := by
    rw [polymerBoltzmann_eq_ite]; split_ifs <;> simp
  let fB : (Polymer X →₀ ℕ) → ℝ := fun n ↦
    if IsSupportedOn n (polymersIn Λ) then absTerm w (fun n ↦ (polymerBoltzmann n).re) n else 0
  have hpos_term (n : Polymer X →₀ ℕ) : configPow (restrictActivity (polymersIn Λ) fun P ↦
      (‖w P‖ : ℂ)) n / (configFactorial n : ℂ) * polymerBoltzmann n = (fB n : ℂ) := by
    by_cases h : IsSupportedOn n (polymersIn Λ)
    · simp only [fB, h, ↓reduceIte, configPow_restrict_of_sup h, absTerm]
      rw [configPow_ofReal, (hb_eq n).1]; push_cast; rfl
    · simp [fB, h, configPow_restrict_of_not_sup h]
  have hΞ_pos_eq : polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ = ∑' n, fB n := by
    rw [polymerPartitionFunReal_def, polymerPartitionFun_eq_pe, poissonEval_def,
      Complex.re_tsum hsum_bpos]; exact tsum_congr fun n ↦ by rw [hpos_term n, Complex.ofReal_re]
  have hterm_nn : ∀ n, 0 ≤ fB n := fun n ↦ by
    dsimp [fB]; split_ifs <;> [exact absTerm_nonneg (hb_eq n).2; exact le_rfl]
  have hnorm_le_Ξpos : ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ := by
    have henn_eq := hΞ_pos_eq ▸ enorm_poisson_tsum_of_real w Λ (c := polymerBoltzmann)
      (fun n ↦ (polymerBoltzmann n).re) hterm_nn (fun _ h ↦ by simp [fB, h])
      (fun _ h ↦ by simp [fB, h]) (fun n ↦ by
        (conv_lhs => rw [(hb_eq n).1]); rw [Complex.norm_real, Real.norm_of_nonneg (hb_eq n).2])
      ((Complex.reCLM.summable hsum_bpos).congr fun n ↦ by simp [hpos_term n])
    exact (ENNReal.ofReal_le_ofReal_iff (hΞ_pos_eq ▸ tsum_nonneg hterm_nn)).mp (by
      rw [ofReal_norm, ← henn_eq, polymerPartitionFun_eq_pe, ← enorm_restrictActivity_poly Λ w]
      exact norm_poissonEval_le _ _)
  have hΞpos_le_prod : polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) := by
    rw [hΞ_pos_eq]; refine Real.tsum_le_of_sum_le hterm_nn fun S ↦ ?_
    let S_Λ := S.filter (fun n ↦ IsSupportedOn n (polymersIn Λ))
    obtain ⟨hF_sub, hS_sup⟩ := biUnion_polymers_subset S_Λ fun _ hn ↦ (Finset.mem_filter.mp hn).2
    have hsum_F_le : ∑ n ∈ S_Λ, absTerm w (fun n ↦ (polymerBoltzmann n).re) n ≤
        polymerPartitionFunReal (fun P ↦ ‖w P‖) (cfgSupp S_Λ : Set X) := by
      rw [← Finset.sum_filter_of_ne (p := fun n ↦ IsSimpleConfig n ∧
        (n.support : Set (Polymer X)).PairwiseDisjoint Subtype.val) fun n _ hnz ↦ by_contra fun hn ↦
        hnz (by rw [absTerm, polymerBoltzmann_eq_ite]; simp [hn]), polymerPartitionFunReal_eq_sum]
      refine Finset.sum_le_sum_of_injOn Finsupp.support (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        rw [eq_finsetConfig_of_isSimpleConfig (Finset.mem_filter.mp hn₁).2.1,
          eq_finsetConfig_of_isSimpleConfig (Finset.mem_filter.mp hn₂).2.1, heq]) (fun p hp ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp; exact Finset.mem_coe.mpr (mem_disjPolys.mpr
          ⟨isSupportedOn_polymersIn_finset_iff.mp (hS_sup n (Finset.mem_filter.mp hn).1),
            (Finset.mem_filter.mp hn).2.2⟩)) (fun n hn ↦ by
        have hs := (Finset.mem_filter.mp hn).2
        rw [absTerm, configFactorial_eq_one_of_isSimpleConfig hs.1, Nat.cast_one, div_one,
          polymerBoltzmann_eq_ite]; simp only [hs, and_self, ↓reduceIte, Complex.one_re, mul_one]
        (conv_lhs => rw [eq_finsetConfig_of_isSimpleConfig hs.1, configPow_finsetConfig])
        rw [finsetPow_def]) (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact (Finset.sum_filter _ _).symm.trans_le <| hsum_F_le.trans <|
      ((polymerPartitionFunReal_norm_eq _ _ (by
        rw [polymerPartitionFunReal_eq_sum]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).symm.trans_le
        (polymerPartitionFun_prod_bounds hp
          (fun y ↦ by simpa only [enorm_ofReal_norm] using hGK y) _).2).trans
        (hΛ.prod_one_add_le_tprod hF_sub)
  exact ⟨⟨hΛ.tprod_one_sub_pos fun x _ ↦ hp.r_lt_one x, hsub_le_Ξneg, hΞneg_le_norm, hnorm_le_Ξpos,
    hΞpos_le_prod, (isWeightFinite_iff_tprod_one_add_lt_top fun x _ ↦ hp.r_nonneg x).mp hΛ⟩,
    ⟨hΩ_norm_enn, hΩ_enn_eq, hΩ_enn_eq ▸ hursell_le,
      hΛ.summable_neg_log_one_sub.tsum_ofReal_lt_top⟩, ⟨hexp_w, hexp_w ▸ Complex.exp_ne_zero _⟩⟩

/-- Variant of `gruber_kunz` accepting the site-sum condition indexed over finite subsets
$\{S \Subset \mathbb X \mid x \in S\}$. -/
theorem gruber_kunz_of_finset {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' S : {S : Finset X // x ∈ S},
      ‖w ⟨S.1, ⟨x, S.2⟩⟩‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) S.1 ≤
        ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    (0 < ∏' x : Λ, (1 - r x.1) ∧
      ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
      ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
      ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
    (‖polymerMayerSeries w Λ‖ₑ ≤ poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
      poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) =
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
      ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
      ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
    (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
      polymerPartitionFun w Λ ≠ 0) := by
  refine gruber_kunz hp (fun x ↦ ?_) hΛ
  let e : {P : Polymer X // x ∈ P.1} ≃ {S : Finset X // x ∈ S} :=
    ⟨fun P ↦ ⟨P.1.1, P.2⟩, fun S ↦ ⟨⟨S.1, ⟨x, S.2⟩⟩, S.2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact (e.tsum_eq fun S ↦ ‖w ⟨S.1, ⟨x, S.2⟩⟩‖ₑ *
    finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) S.1).trans_le (hGK x)

end Papers.arxiv_2606_29404
