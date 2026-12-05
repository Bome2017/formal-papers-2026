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

public import Papers.arxiv_2606_29404.ConvolutionSeries

/-!
# Conditional Boltzmann Factors, Ursell Functions, and Convolutional Boltzmann Identities

This module formalizes the canonical configuration-tuple representation, conditional
multiplicativity of $\kappa(\bullet \mid \mathbf b)$, equivalence between
$\varphi = \log_\ast \kappa$ and the cluster-hypergraph Ursell sum, site-wise hard-core simplicity
characterizations, and the convolutional Boltzmann algebra $\psi(\mathbf m, \bullet \mid \mathbf b)$
from `arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».ConfigIdx`, `configTuple`, `tupleConfig_configTuple`, `card_configIdx`,
  `tupleSubConfig_sumElim`, `condPotential_add_right`, `condBoltzmann_add_left`,
  `condBoltzmann_diracConfig`, `condUrsell_zero_left`, `ursellFun_zero`,
  `condBoltzmann_eq_convExp_condUrsell`, `boltzmannFactor_eq_convExp_ursellFun`,
  `ursellFun_tupleConfig_eq_clusterUrsellTuple`, `ursellFun_diracConfig`,
  `isSimplePotential_iff_top`, `IsSimplePotential.condBoltzmann_eq_zero_of_not_isCondSimpleConfig`,
  `IsSimplePotential.boltzmannFactor_eq_zero_of_not_isSimpleConfig`,
  `isSimplePotential_iff_boltzmannFactor_eq_zero`.
* `Papers.«arxiv-2606.29404».convBoltzmann_zero_left`, `convBoltzmann_zero_middle`,
  `IsSimplePotential.convBoltzmann_eq_zero_of_not_isCondSimpleConfig`,
  `IsSimplePotential.absCorrSeries_eq_zero_of_not_isCondSimpleConfig`, `convBoltzmann_add_left`,
  `convBoltzmann_tupleConfig_eq_sum_univPartitions`,
  `shiftDeriv_tupleConfig_condUrsell_eq_sum_univPartitions`, `convBoltzmann_diracConfig`,
  `convBoltzmann_diracConfig_zero`, `IsSimplePotential.shiftDeriv_nsmul_diracConfig_condUrsell`.

## Source correspondence

* `arXiv:2606.29404v1`, Section 4 (`\label{sec:prelims-conditional-root-KS}`) and Subsection 4.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

/-! ### 1. Canonical Tuple Representation, Conditional Multiplicativity, and Simplicity -/

/-- Canonical finite index type $\bigsqcup_{x \in \mathrm{supp}(\mathbf n)} \{0, \dots, n_x - 1\}$
indexing the particles of a configuration $\mathbf n \in \mathbf N(\mathbb X)$. -/
abbrev ConfigIdx {X : Type*} (n : X →₀ ℕ) : Type _ :=
  Σ x : n.support, Fin (n x.1)

/-- Canonical particle tuple $\mathbf x : \mathrm{ConfigIdx}(\mathbf n) \to \mathbb X$ whose
symmetrized configuration equals $\mathbf n$. -/
def configTuple {X : Type*} (n : X →₀ ℕ) (i : ConfigIdx n) : X :=
  i.1.1

private lemma finset_sum_finsupp_apply {ι Y : Type*} (s : Finset ι) (f : ι → (Y →₀ ℕ)) (y : Y) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- The symmetrized configuration of `configTuple n` equals `n`. -/
@[simp]
theorem tupleConfig_configTuple {X : Type*} (n : X →₀ ℕ) :
    tupleConfig (configTuple n) = n := by
  classical
  rw [tupleConfig_def, Fintype.sum_sigma]
  simp only [configTuple, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext y
  rw [Finset.sum_coe_sort n.support (fun x ↦ n x • diracConfig x), finset_sum_finsupp_apply]
  by_cases hy : y ∈ n.support
  · rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [diracConfig_apply_of_ne hxy])
      (fun h ↦ absurd hy h)]; simp
  · rw [Finsupp.notMem_support_iff.mp hy]
    exact Finset.sum_eq_zero fun x hx ↦ by
      simp [diracConfig_apply_of_ne (fun h : x = y ↦ hy (h ▸ hx))]

/-- The cardinality of `ConfigIdx n` equals `configCard n`. -/
theorem card_configIdx {X : Type*} (n : X →₀ ℕ) :
    Fintype.card (ConfigIdx n) = configCard n := by
  rw [Fintype.card_sigma, configCard_def, Finsupp.sum]
  simp only [Fintype.card_fin]; exact Finset.sum_coe_sort n.support (fun x ↦ n x)

private lemma tupleConfig_sumElim {J K X : Type*} [Fintype J] [Fintype K]
    (xs : J → X) (ys : K → X) :
    tupleConfig (Sum.elim xs ys) = tupleConfig xs + tupleConfig ys := by
  rw [tupleConfig_def, tupleConfig_def, tupleConfig_def, Fintype.sum_sum_type]; rfl

/-- Decomposition of `tupleSubConfig` on a disjoint union of index sets. -/
theorem tupleSubConfig_sumElim {J K X : Type*} (xs : J → X) (ys : K → X)
    (S : Finset (J ⊕ K)) :
    tupleSubConfig (Sum.elim xs ys) S =
      tupleSubConfig xs S.toLeft + tupleSubConfig ys S.toRight := by
  classical
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S)]
  rw [tupleSubConfig_def, tupleSubConfig_def, tupleSubConfig_def,
    show (fun i : J ⊕ K ↦ diracConfig (Sum.elim xs ys i)) =
      Sum.elim (fun j ↦ diracConfig (xs j)) (fun k ↦ diracConfig (ys k)) by ext (_ | _) <;> rfl,
    Finset.sum_sumElim]

private lemma toLeft_toRight_ext {α β : Type*} {S₁ S₂ : Finset (α ⊕ β)}
    (hL : S₁.toLeft = S₂.toLeft) (hR : S₁.toRight = S₂.toRight) : S₁ = S₂ := by
  rw [← Finset.toLeft_disjSum_toRight (u := S₁), ← Finset.toLeft_disjSum_toRight (u := S₂), hL, hR]

private lemma sum_poissonAntidiag_smul_tupleConfig {J X M : Type*} [Fintype J] [AddCommMonoid M]
    (xs : J → X) (g : (X →₀ ℕ) → M) :
    ∑ cd ∈ poissonAntidiag (tupleConfig xs), multiChoose (tupleConfig xs) cd.1 • g cd.1 =
      ∑ S ∈ (Finset.univ : Finset J).powerset, g (tupleSubConfig xs S) := by
  classical
  have hcompl : ∀ S : Finset J,
      tupleSubConfig xs S + tupleSubConfig xs (Finset.univ \ S) = tupleConfig xs := fun S ↦ by
    rw [tupleSubConfig_def, tupleSubConfig_def, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S), ← tupleSubConfig_def,
      tupleSubConfig_univ]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset J ↦ (tupleSubConfig xs S, tupleSubConfig xs (Finset.univ \ S)))
    (t := poissonAntidiag (tupleConfig xs)) (fun S _ ↦ mem_poissonAntidiag.mpr (hcompl S))]
  refine Finset.sum_congr rfl fun ⟨c, d⟩ hcd ↦ ?_
  have hfilt : ((Finset.univ : Finset J).powerset.filter fun S ↦
      (tupleSubConfig xs S, tupleSubConfig xs (Finset.univ \ S)) = (c, d)) =
      @Finset.filter _ (fun S : Finset J ↦ tupleSubConfig xs S = c)
        (Classical.decPred _) Finset.univ.powerset := by
    ext S; rw [Finset.mem_filter, (@Finset.mem_filter _ _ (Classical.decPred _) _ _)]
    simp only [Finset.mem_powerset, Finset.subset_univ, true_and, Prod.mk.injEq]
    exact ⟨And.left, fun hSc ↦ ⟨hSc, add_left_cancel (a := c)
      (by rw [← hSc, hcompl S, ← mem_poissonAntidiag.mp hcd, hSc])⟩⟩
  rw [hfilt, Finset.sum_congr rfl fun S hS ↦ by
      rw [((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).2],
    Finset.sum_const, card_univ_powerset_filter_tupleSubConfig_eq]

/-- Addition law $V(\mathbf k \mid \mathbf n + \mathbf b) = \sum_{\mathbf c} \binom{\mathbf n}
{\mathbf c} V(\mathbf k + \mathbf c \mid \mathbf b)$ for conditional potentials. -/
theorem condPotential_add_right {X : Type*} (V : Potential X) (k n b : X →₀ ℕ) :
    condPotential V k (n + b) =
      ∑ cd ∈ poissonAntidiag n, multiChoose n cd.1 • condPotential V (k + cd.1) b := by
  classical
  have hn := (tupleConfig_configTuple n).symm; have hb := (tupleConfig_configTuple b).symm
  conv_lhs => rw [hn, hb, ← tupleConfig_sumElim, condPotential_tupleConfig]
  conv_rhs => rw [hn, sum_poissonAntidiag_smul_tupleConfig (configTuple n)
    (fun c ↦ condPotential V (k + c) b)]
  simp_rw [hb, condPotential_tupleConfig]; rw [← Finset.sum_product']
  exact Finset.sum_bij (fun S _ ↦ (S.toLeft, S.toRight))
    (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)
    (fun _ _ _ _ heq ↦ toLeft_toRight_ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
    (fun ⟨S, T⟩ _ ↦ ⟨S.disjSum T, Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩)
    fun S _ ↦ by rw [tupleSubConfig_sumElim, add_assoc]

/-- Conditional multiplicativity $\kappa(\mathbf m + \mathbf n \mid \mathbf b) =
\kappa(\mathbf m \mid \mathbf n + \mathbf b) \kappa(\mathbf n \mid \mathbf b)$. -/
theorem condBoltzmann_add_left {X : Type*} (V : Potential X) (m n b : X →₀ ℕ) :
    condBoltzmann V (m + n) b = condBoltzmann V m (n + b) * condBoltzmann V n b := by
  classical
  let M := ConfigIdx m; let N := ConfigIdx n
  rw [← tupleConfig_configTuple m, ← tupleConfig_configTuple n, ← tupleConfig_sumElim,
    condBoltzmann_tupleConfig_eq_expNeg, condBoltzmann_tupleConfig_eq_expNeg,
    condBoltzmann_tupleConfig_eq_expNeg, ← expNeg_add, tupleConfig_configTuple n]
  congr 1
  let allNE := (Finset.univ : Finset (M ⊕ N)).powerset.filter Finset.Nonempty
  rw [← Finset.sum_filter_add_sum_filter_not allNE (fun S : Finset (M ⊕ N) ↦ S.toLeft.Nonempty)]
  congr 1
  · simp_rw [condPotential_add_right]
    conv_rhs =>
      arg 2; ext S; rw [← tupleConfig_configTuple n, sum_poissonAntidiag_smul_tupleConfig
        (configTuple n) (fun c ↦ condPotential V (tupleSubConfig (configTuple m) S + c) b)]
    rw [← Finset.sum_product']
    exact Finset.sum_bij (fun S _ ↦ (S.toLeft, S.toRight))
      (fun _ hS ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hS).2⟩,
        Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)
      (fun _ _ _ _ heq ↦ toLeft_toRight_ext (Prod.mk.inj heq).1 (Prod.mk.inj heq).2)
      (fun ⟨S, T⟩ hp ↦ let ⟨_, ⟨j, hj⟩⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).1
        ⟨S.disjSum T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            ⟨Sum.inl j, Finset.mem_disjSum.mpr (Or.inl ⟨j, hj, rfl⟩)⟩⟩,
          by simpa using ⟨j, hj⟩⟩, by simp⟩)
      fun S _ ↦ by rw [tupleSubConfig_sumElim]
  · exact Finset.sum_bij (fun S _ ↦ S.toRight)
      (fun _ hS ↦ by
        rcases Finset.mem_filter.mp hS with ⟨hSall, hLemp⟩
        rcases Finset.mem_filter.mp hSall with ⟨_, ⟨j | k, hu⟩⟩
        · exact (hLemp ⟨j, Finset.mem_toLeft.mpr hu⟩).elim
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            ⟨k, Finset.mem_toRight.mpr hu⟩⟩)
      (fun _ hS₁ _ hS₂ heq ↦ toLeft_toRight_ext
        ((Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS₁).2).trans
          (Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS₂).2).symm) heq)
      (fun T hT ↦ let ⟨_, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hT
        ⟨(∅ : Finset M).disjSum T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            ⟨Sum.inr k, Finset.mem_disjSum.mpr (Or.inr ⟨k, hk, rfl⟩)⟩⟩,
          by rw [Finset.toLeft_disjSum]; simp⟩, Finset.toRight_disjSum⟩)
      fun S hS ↦ by
        rw [tupleSubConfig_sumElim, Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS).2,
          tupleSubConfig_empty, zero_add]

/-- The conditional Ursell function vanishes at the empty configuration. -/
@[simp]
theorem condUrsell_zero_left {X : Type*} (V : Potential X) (b : X →₀ ℕ) :
    condUrsell V 0 b = 0 := by
  rw [condUrsell_apply, convLog_apply_zero (condBoltzmann_zero_left V b)]

/-- The unconditional Ursell function vanishes at the empty configuration. -/
@[simp]
theorem ursellFun_zero {X : Type*} (V : Potential X) : ursellFun V 0 = 0 := by
  rw [ursellFun_def, condUrsell_zero_left]

/-- Exponential identity $\kappa(\bullet \mid \mathbf b) = \exp_\ast \varphi(\bullet \mid
\mathbf b)$. -/
theorem condBoltzmann_eq_convExp_condUrsell {X : Type*} (V : Potential X) (b : X →₀ ℕ) :
    (fun k ↦ condBoltzmann V k b) = convExp (fun k ↦ condUrsell V k b) := by
  rw [show (fun k ↦ condUrsell V k b) = convLog (fun k ↦ condBoltzmann V k b) from
    funext fun k ↦ condUrsell_apply V k b, convExp_convLog (condBoltzmann_zero_left V b)]

/-- Exponential identity $\kappa = \exp_\ast \varphi$ for the unconditional Boltzmann factor. -/
theorem boltzmannFactor_eq_convExp_ursellFun {X : Type*} (V : Potential X) :
    boltzmannFactor V = convExp (ursellFun V) := by
  rw [show boltzmannFactor V = fun k ↦ condBoltzmann V k 0 from
      funext fun k ↦ boltzmannFactor_def V k,
    show ursellFun V = fun k ↦ condUrsell V k 0 from funext fun k ↦ ursellFun_def V k]
  exact condBoltzmann_eq_convExp_condUrsell V 0

private lemma mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) (s : Finset α) (b : β) :
    b ∈ Equiv.finsetCongr e s ↔ e.symm b ∈ s := by simp [Equiv.finsetCongr_apply]

private lemma apply_mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) (s : Finset α) (a : α) :
    e a ∈ Equiv.finsetCongr e s ↔ a ∈ s := by
  rw [mem_finsetCongr_iff, Equiv.symm_apply_apply]

private lemma sum_prod_finsetCongr {A B : Type*} (e : A ≃ B)
    (sA : Finset (Finset (Finset A))) (sB : Finset (Finset (Finset B)))
    (wA : Finset A → ℂ) (wB : Finset B → ℂ)
    (hs : ∀ h, h ∈ sA ↔ Equiv.finsetCongr (Equiv.finsetCongr e) h ∈ sB)
    (hw : ∀ s, wA s = wB (Equiv.finsetCongr e s)) :
    ∑ h ∈ sA, ∏ s ∈ h, wA s = ∑ h ∈ sB, ∏ t ∈ h, wB t := by
  let liftE := Equiv.finsetCongr e; let liftH := Equiv.finsetCongr liftE
  refine Finset.sum_bij (fun h _ ↦ liftH h) (fun h hh ↦ (hs h).mp hh)
    (fun _ _ _ _ heq ↦ liftH.injective heq)
    (fun h' hh' ↦ ⟨liftH.symm h', (hs _).mpr (by rwa [Equiv.apply_symm_apply]),
      Equiv.apply_symm_apply _ _⟩) fun h _ ↦
    Finset.prod_bij (fun s _ ↦ liftE s) (fun s hs' ↦ (apply_mem_finsetCongr_iff liftE h s).mpr hs')
      (fun _ _ _ _ heq ↦ liftE.injective heq)
      (fun t ht ↦ ⟨liftE.symm t, (mem_finsetCongr_iff liftE h t).mp ht, Equiv.apply_symm_apply _ _⟩)
      fun s _ ↦ hw s

private lemma tupleSubConfig_finsetCongr {A B X : Type*} (e : A ≃ B)
    (xs : A → X) (ys : B → X) (hxy : ∀ a, ys (e a) = xs a) (s : Finset A) :
    tupleSubConfig ys (Equiv.finsetCongr e s) = tupleSubConfig xs s := by
  rw [Equiv.finsetCongr_apply, tupleSubConfig_def, tupleSubConfig_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [hxy a]

private lemma clusterUrsellTuple_congr_equiv {J K X : Type*} [Fintype J] [Fintype K]
    (V : Potential X) (xs : J → X) (ys : K → X) (e : J ≃ K) (hxy : ∀ j, ys (e j) = xs j) :
    clusterUrsellTuple V xs = clusterUrsellTuple V ys := by
  classical
  rw [clusterUrsellTuple_def, clusterUrsellTuple_def]
  let liftE := Equiv.finsetCongr e; let liftH := Equiv.finsetCongr liftE
  refine sum_prod_finsetCongr e _ _ _ _ (fun h ↦ ?_) fun s ↦ by
    rw [tupleSubConfig_finsetCongr e xs ys hxy s]
  rw [mem_clusterHypergraphs, mem_clusterHypergraphs]
  have hne : (∀ s ∈ h, s.Nonempty) ↔ ∀ t ∈ liftH h, t.Nonempty :=
    ⟨fun hh t ht ↦ let ⟨j, hj⟩ := hh (liftE.symm t) ((mem_finsetCongr_iff liftE h t).mp ht)
      ⟨e j, by rw [← Equiv.apply_symm_apply liftE t]
               exact (apply_mem_finsetCongr_iff e _ j).mpr hj⟩,
     fun hh s hs ↦ let ⟨k, hk⟩ := hh (liftE s) ((apply_mem_finsetCongr_iff liftE h s).mpr hs)
      ⟨e.symm k, (mem_finsetCongr_iff e s k).mp hk⟩⟩
  have hiso : primalSimpleGraph h ≃g primalSimpleGraph (liftH h) :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        simp only [primalSimpleGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        refine and_congr_right fun _ ↦ ⟨fun ⟨t, ht, hu, hv⟩ ↦
          ⟨liftE.symm t, (mem_finsetCongr_iff liftE h t).mp ht,
            (apply_mem_finsetCongr_iff e _ u).mp (by rwa [Equiv.apply_symm_apply]),
            (apply_mem_finsetCongr_iff e _ v).mp (by rwa [Equiv.apply_symm_apply])⟩,
          fun ⟨s, hs, hu, hv⟩ ↦ ⟨liftE s, (apply_mem_finsetCongr_iff liftE h s).mpr hs,
            (apply_mem_finsetCongr_iff e s u).mpr hu, (apply_mem_finsetCongr_iff e s v).mpr hv⟩⟩ }
  exact and_congr hne hiso.connected_iff

private lemma clusterUrsellTuple_configTuple_tupleConfig {J X : Type*} [Fintype J]
    (V : Potential X) (xs : J → X) :
    clusterUrsellTuple V (configTuple (tupleConfig xs)) = clusterUrsellTuple V xs := by
  classical
  let n := tupleConfig xs
  have hcard : ∀ x : X, (Finset.univ.filter fun j : J ↦ xs j = x).card = n x := fun x ↦ by
    rw [show n = tupleConfig xs from rfl, tupleConfig_def, finset_sum_finsupp_apply,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : xs j = x <;> [ (subst h; simp); simp [h, diracConfig_apply_of_ne h] ]
  let efib (x : n.support) : Fin (n x.1) ≃ {j : J // xs j = x.1} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hcard x.1])).symm
  let e2 : (Σ x : n.support, {j : J // xs j = x.1}) ≃ J :=
    { toFun := fun p ↦ p.2.1
      invFun := fun j ↦ ⟨⟨xs j, Finsupp.mem_support_iff.mpr (by
        rw [← hcard (xs j)]
        exact (Finset.card_pos.mpr ⟨j, (Finset.mem_filter (p := fun j' : J ↦ xs j' = xs j)).mpr
          ⟨Finset.mem_univ j, rfl⟩⟩).ne')⟩, ⟨j, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, hj⟩⟩ ↦ by dsimp only at hj ⊢; subst hj; rfl
      right_inv := fun _ ↦ rfl }
  exact clusterUrsellTuple_congr_equiv V _ xs ((Equiv.sigmaCongrRight efib).trans e2)
    fun ⟨x, k⟩ ↦ (efib x k).2

/-- Equality of $\varphi = \log_\ast \kappa$ and the cluster hypergraph Ursell sum. -/
theorem ursellFun_tupleConfig_eq_clusterUrsellTuple {J X : Type*} [Fintype J] (V : Potential X)
    (xs : J → X) :
    ursellFun V (tupleConfig xs) = clusterUrsellTuple V xs := by
  let g : (X →₀ ℕ) → ℂ := fun n ↦ clusterUrsellTuple V (configTuple n)
  have hg0 : g 0 = 0 := by
    have : IsEmpty (ConfigIdx (0 : X →₀ ℕ)) := ⟨fun ⟨⟨_, hx⟩, _⟩ ↦ by simp at hx⟩
    rw [show g 0 = clusterUrsellTuple V (configTuple (0 : X →₀ ℕ)) from rfl,
      clusterUrsellTuple_def, clusterHypergraphs_of_isEmpty, Finset.sum_empty]
  have hexp : convExp g = boltzmannFactor V := by
    ext n; rw [← tupleConfig_configTuple n, convExp_tupleConfig (configTuple n) hg0,
      boltzmannFactor_tupleConfig_eq_sum_univPartitions]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
    rw [show tupleSubConfig (configTuple n) B = tupleConfig (fun b : B ↦ configTuple n b.1) by
      rw [tupleSubConfig_def, tupleConfig_def, ← Finset.sum_coe_sort B]]
    exact clusterUrsellTuple_configTuple_tupleConfig V _
  have hgeq : g = ursellFun V := by
    ext n; rw [eq_convLog_of_convExp_eq hg0 hexp, ursellFun_def, condUrsell_apply]
    congr 1; ext k; exact boltzmannFactor_def V k
  rw [← hgeq]; exact clusterUrsellTuple_configTuple_tupleConfig V xs

/-- Single-site conditional Boltzmann formula $\kappa(\delta_x \mid \mathbf b) =
e^{-V(\delta_x \mid \mathbf b)}$. -/
theorem condBoltzmann_diracConfig {X : Type*} (V : Potential X) (x : X) (b : X →₀ ℕ) :
    condBoltzmann V (diracConfig x) b = expNeg (condPotential V (diracConfig x) b) := by
  have htc : tupleConfig (fun _ : Unit ↦ x) = diracConfig x := by
    rw [tupleConfig_def, Fintype.sum_unique]
  rw [← htc, condBoltzmann_tupleConfig_eq_expNeg,
    show (Finset.univ : Finset Unit).powerset.filter Finset.Nonempty = {Finset.univ} by decide,
    Finset.sum_singleton, tupleSubConfig_univ, htc]

/-- Single-particle Ursell value $\varphi(\delta_x) = e^{-V(\delta_x)}$. -/
theorem ursellFun_diracConfig {X : Type*} (V : Potential X) (x : X) :
    ursellFun V (diracConfig x) = expNeg (V (diracConfig x)) := by
  have hd := congrFun (shiftDeriv_dirac_convLog x (h := fun k ↦ condBoltzmann V k 0)
    (condBoltzmann_zero_left V 0)) 0
  rw [shiftDeriv_apply, add_zero, poissonConv_apply_zero,
    convInv_apply_zero (h := fun k ↦ condBoltzmann V k 0) (condBoltzmann_zero_left V 0),
    one_mul, shiftDeriv_apply, add_zero, ← condUrsell_apply, ← ursellFun_def,
    condBoltzmann_diracConfig, condPotential_zero_right] at hd
  exact hd

private lemma expNeg_eq_zero_iff (w : WithTop ℂ) : expNeg w = 0 ↔ w = ⊤ := by
  cases w <;> simp [Complex.exp_ne_zero]

/-- Simplicity of a potential is equivalent to hard-core exclusion $V(\delta_x) = +\infty$ or
$V(2 \delta_x) = +\infty$ at every site $x \in \mathbb X$. -/
theorem isSimplePotential_iff_top {X : Type*} {V : Potential X} :
    IsSimplePotential V ↔ ∀ x : X, V (diracConfig x) = ⊤ ∨ V (2 • diracConfig x) = ⊤ := by
  rw [isSimplePotential_iff]; refine forall_congr' fun x ↦ ?_
  have htc : tupleConfig (fun _ : Bool ↦ x) = 2 • diracConfig x := by
    rw [tupleConfig_def, Fintype.sum_bool, two_smul]
  rw [← htc, boltzmannFactor_tupleConfig_eq_expNeg, expNeg_sum,
    show (Finset.univ : Finset Bool).powerset.filter Finset.Nonempty =
      {{true}, {false}, Finset.univ} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    show tupleSubConfig (fun _ : Bool ↦ x) {true} = diracConfig x by
      rw [tupleSubConfig_def, Finset.sum_singleton],
    show tupleSubConfig (fun _ : Bool ↦ x) {false} = diracConfig x by
      rw [tupleSubConfig_def, Finset.sum_singleton],
    tupleSubConfig_univ, htc, mul_eq_zero, mul_eq_zero, or_self_left,
    expNeg_eq_zero_iff, expNeg_eq_zero_iff]

private lemma condBoltzmann_diracConfig_diracConfig_add_eq_zero {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (x : X) (b' : X →₀ ℕ) :
    condBoltzmann V (diracConfig x) (diracConfig x + b') = 0 := by
  classical
  rw [condBoltzmann_diracConfig, expNeg_eq_zero_iff, condPotential_apply]
  have hmem_top : ∀ {p} (_ : p ∈ poissonAntidiag (diracConfig x + b')),
      multiChoose (diracConfig x + b') p.1 • V (diracConfig x + p.1) = ⊤ →
      ∑ kl ∈ poissonAntidiag (diracConfig x + b'),
        multiChoose (diracConfig x + b') kl.1 • V (diracConfig x + kl.1) = ⊤ := fun hp htop ↦ by
    rw [← Finset.add_sum_erase _ _ hp, htop, WithTop.top_add]
  rcases isSimplePotential_iff_top.mp hV x with h1 | h2
  · exact hmem_top (p := (0, diracConfig x + b')) (mem_poissonAntidiag.mpr (zero_add _)) (by
      simp [h1])
  · refine hmem_top (p := (diracConfig x, b')) (mem_poissonAntidiag.mpr rfl) ?_
    have hmne : multiChoose (diracConfig x + b') (diracConfig x) ≠ 0 := fun h0 ↦
      configFactorial_ne_zero (diracConfig x + b') <| by
        have hm := multiChoose_mul_factorial_of_add (n := diracConfig x + b')
          (k := diracConfig x) (l := b') rfl
        rw [h0, zero_mul] at hm; exact hm.symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmne
    dsimp only; rw [← two_smul ℕ (diracConfig x), h2, hm, succ_nsmul, WithTop.add_top]

/-- Under a simple potential, $\kappa(\mathbf n \mid \mathbf b) = 0$ whenever $\mathbf n$ is not
conditionally simple relative to $\mathbf b$. -/
theorem IsSimplePotential.condBoltzmann_eq_zero_of_not_isCondSimpleConfig {X : Type*}
    {V : Potential X} (hV : IsSimplePotential V) {n b : X →₀ ℕ}
    (hnb : ¬ IsCondSimpleConfig n b) :
    condBoltzmann V n b = 0 := by
  have hsplit_fn : ∀ {a : X →₀ ℕ} {x : X} {k : ℕ}, k ≤ a x →
      k • diracConfig x + (a - k • diracConfig x) = a := fun {a x k} hk ↦ by
    ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne x y with rfl | hxy
    · rw [diracConfig_apply_self]; lia
    · rw [diracConfig_apply_of_ne hxy]; lia
  have hsite : ∃ x : X, 2 ≤ n x ∨ (1 ≤ n x ∧ 1 ≤ b x) := by
    rw [isCondSimpleConfig_iff, isSimpleConfig_iff] at hnb; push Not at hnb
    by_cases hs : ∀ x, n x ≤ 1
    · rcases hnb hs with ⟨x, hnx, hbx⟩
      exact ⟨x, Or.inr ⟨Nat.pos_of_ne_zero hnx, Nat.pos_of_ne_zero hbx⟩⟩
    · push Not at hs; rcases hs with ⟨x, hx⟩; exact ⟨x, Or.inl (by lia)⟩
  rcases hsite with ⟨x, h2 | ⟨hn1, hb1⟩⟩
  · have hs := hsplit_fn h2; rw [two_smul, add_assoc] at hs
    rw [← hs, condBoltzmann_add_left, add_assoc,
      condBoltzmann_diracConfig_diracConfig_add_eq_zero hV, zero_mul]
  · have hn := hsplit_fn hn1; have hb := hsplit_fn hb1; rw [one_smul] at hn hb
    rw [← hn, condBoltzmann_add_left]; conv_lhs => rw [← hb]
    rw [add_left_comm, condBoltzmann_diracConfig_diracConfig_add_eq_zero hV, zero_mul]

/-- Under a simple potential, $\kappa(\mathbf n) = 0$ whenever $\mathbf n$ is not simple. -/
theorem IsSimplePotential.boltzmannFactor_eq_zero_of_not_isSimpleConfig {X : Type*}
    {V : Potential X} (hV : IsSimplePotential V) {n : X →₀ ℕ} (hn : ¬ IsSimpleConfig n) :
    boltzmannFactor V n = 0 := by
  rw [boltzmannFactor_def]
  exact hV.condBoltzmann_eq_zero_of_not_isCondSimpleConfig (by simpa using hn)

/-- Simplicity of a potential is equivalent to vanishing of $\kappa(\mathbf n)$ on all non-simple
configurations $\mathbf n \notin \mathbf F$. -/
theorem isSimplePotential_iff_boltzmannFactor_eq_zero {X : Type*} {V : Potential X} :
    IsSimplePotential V ↔ ∀ n : X →₀ ℕ, ¬ IsSimpleConfig n → boltzmannFactor V n = 0 := by
  refine ⟨fun hV _ hn ↦ hV.boltzmannFactor_eq_zero_of_not_isSimpleConfig hn, fun h ↦ ?_⟩
  rw [isSimplePotential_iff]
  exact fun x ↦ h (2 • diracConfig x) fun hs ↦ by have hx := isSimpleConfig_iff.mp hs x; simp at hx

/-! ### 2. Convolutional Boltzmann Factors and Möbius/Clique Formulas -/

/-- The convolutional Boltzmann factor at $\mathbf m = 0$ is the convolution unit. -/
@[simp]
theorem convBoltzmann_zero_left {X : Type*} (V : Potential X) (n b : X →₀ ℕ) :
    convBoltzmann V 0 n b = convOne n := by
  rw [convBoltzmann_apply, shiftDeriv_zero]
  exact congrFun (convInv_poissonConv_self (condBoltzmann_zero_left V b)) n

/-- Evaluating $\psi(\mathbf m, \mathbf n \mid \mathbf b)$ at $\mathbf n = 0$ recovers
$\kappa(\mathbf m \mid \mathbf b)$. -/
@[simp]
theorem convBoltzmann_zero_middle {X : Type*} (V : Potential X) (m b : X →₀ ℕ) :
    convBoltzmann V m 0 b = condBoltzmann V m b := by
  rw [convBoltzmann_apply, poissonConv_apply_zero,
    convInv_apply_zero (condBoltzmann_zero_left V b), one_mul, shiftDeriv_apply, add_zero]

private lemma shiftDeriv_condBoltzmann_eq_smul {X : Type*} (V : Potential X) (m b : X →₀ ℕ) :
    shiftDeriv m (fun k ↦ condBoltzmann V k b) =
      condBoltzmann V m b • (fun k ↦ condBoltzmann V k (m + b)) := by
  ext k
  rw [shiftDeriv_apply, Pi.smul_apply, smul_eq_mul, add_comm m k, condBoltzmann_add_left, mul_comm]

/-- Under a simple potential, $\psi(\mathbf m, \mathbf n \mid \mathbf b) = 0$ whenever $\mathbf m$
is not conditionally simple relative to $\mathbf b$. -/
theorem IsSimplePotential.convBoltzmann_eq_zero_of_not_isCondSimpleConfig {X : Type*}
    {V : Potential X} (hV : IsSimplePotential V) {m b : X →₀ ℕ}
    (hmb : ¬ IsCondSimpleConfig m b) (n : X →₀ ℕ) :
    convBoltzmann V m n b = 0 := by
  rw [convBoltzmann_apply, shiftDeriv_condBoltzmann_eq_smul,
    hV.condBoltzmann_eq_zero_of_not_isCondSimpleConfig hmb, zero_smul, poissonConv_zero]; rfl

/-- Under a simple potential, $\xi_\Lambda(\mathbf m \mid \mathbf b) = 0$ whenever $\mathbf m$ is
not conditionally simple relative to $\mathbf b$. -/
theorem IsSimplePotential.absCorrSeries_eq_zero_of_not_isCondSimpleConfig {X : Type*}
    {V : Potential X} (hV : IsSimplePotential V) (z : X → ℂ) (Λ : Set X) {m b : X →₀ ℕ}
    (hmb : ¬ IsCondSimpleConfig m b) :
    absCorrSeries V z Λ m b = 0 := by
  rw [absCorrSeries_def, poissonEvalENNReal_def]
  simp [hV.convBoltzmann_eq_zero_of_not_isCondSimpleConfig hmb]

/-- Conditional convolution identity $\psi(\mathbf m + \mathbf n, \bullet \mid \mathbf b) =
\psi(\mathbf m, \bullet \mid \mathbf n + \mathbf b) \ast
\psi(\mathbf n, \bullet \mid \mathbf b)$. -/
theorem convBoltzmann_add_left {X : Type*} (V : Potential X) (m n l b : X →₀ ℕ) :
    convBoltzmann V (m + n) l b =
      poissonConv (fun k ↦ convBoltzmann V m k (n + b)) (fun k ↦ convBoltzmann V n k b) l := by
  have hcb : ∀ p q : X →₀ ℕ, (fun k ↦ convBoltzmann V p k q) =
      condBoltzmann V p q • poissonConv (convInv (fun k ↦ condBoltzmann V k q))
        (fun k ↦ condBoltzmann V k (p + q)) := fun p q ↦ by
    ext k; rw [convBoltzmann_apply, shiftDeriv_condBoltzmann_eq_smul, poissonConv_smul]
  refine congrFun (f := fun k ↦ convBoltzmann V (m + n) k b) ?_ l
  rw [hcb (m + n) b, hcb m (n + b), hcb n b, condBoltzmann_add_left, smul_poissonConv,
    poissonConv_smul, smul_smul, poissonConv_assoc,
    show (fun k ↦ condBoltzmann V k (m + (n + b))) = (fun k ↦ condBoltzmann V k (m + n + b)) from
      funext fun k ↦ by rw [add_assoc]]
  congr 1
  rw [poissonConv_comm (fun k ↦ condBoltzmann V k (m + n + b)),
    poissonConv_assoc (convInv (fun k ↦ condBoltzmann V k b)),
    ← poissonConv_assoc (convInv (fun k ↦ condBoltzmann V k (n + b))),
    poissonConv_comm (convInv (fun k ↦ condBoltzmann V k (n + b)))
      (convInv (fun k ↦ condBoltzmann V k b)),
    poissonConv_assoc (convInv (fun k ↦ condBoltzmann V k b)),
    ← poissonConv_assoc (convInv (fun k ↦ condBoltzmann V k (n + b))),
    convInv_poissonConv_self (condBoltzmann_zero_left V (n + b)), convOne_poissonConv]

/-- Partition-convolution expansion of $\psi(\mathbf x, \bullet \mid \mathbf b)$. -/
theorem convBoltzmann_tupleConfig_eq_sum_univPartitions {J X : Type*} [Fintype J]
    (V : Potential X) (xs : J → X) (l b : X →₀ ℕ) :
    convBoltzmann V (tupleConfig xs) l b =
      (∑ P ∈ univPartitions J,
        poissonFinConv (fun B : partitionParts P ↦
          shiftDeriv (tupleSubConfig xs B.1) (fun k ↦ condUrsell V k b))) l := by
  refine congrFun (f := fun k ↦ convBoltzmann V (tupleConfig xs) k b) ?_ l
  rw [show (fun k ↦ convBoltzmann V (tupleConfig xs) k b) =
        poissonConv (convInv (fun k ↦ condBoltzmann V k b))
          (shiftDeriv (tupleConfig xs) (fun k ↦ condBoltzmann V k b)) from
      funext fun k ↦ convBoltzmann_apply V (tupleConfig xs) k b]
  conv_lhs =>
    arg 2; rw [condBoltzmann_eq_convExp_condUrsell V b,
      shiftDeriv_tupleConfig_convExp xs (condUrsell_zero_left V b),
      ← condBoltzmann_eq_convExp_condUrsell V b]
  rw [← poissonConv_assoc, convInv_poissonConv_self (condBoltzmann_zero_left V b),
    convOne_poissonConv]

/-- Möbius inverse formula for $D^{\mathbf x} \varphi(\bullet \mid \mathbf b)$. -/
theorem shiftDeriv_tupleConfig_condUrsell_eq_sum_univPartitions {J X : Type*} [Fintype J]
    [Nonempty J] (V : Potential X) (xs : J → X) (b : X →₀ ℕ) :
    shiftDeriv (tupleConfig xs) (fun k ↦ condUrsell V k b) =
      ∑ P ∈ univPartitions J,
        ((-1 : ℂ) ^ ((partitionParts P).card - 1) *
          (((partitionParts P).card - 1).factorial : ℂ)) •
          poissonFinConv (fun B : partitionParts P ↦
            fun k ↦ convBoltzmann V (tupleSubConfig xs B.1) k b) := by
  rw [show (fun k ↦ condUrsell V k b) = convLog (fun k ↦ condBoltzmann V k b) from
      funext fun k ↦ condUrsell_apply V k b,
    shiftDeriv_tupleConfig_convLog xs (condBoltzmann_zero_left V b)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 2; funext B; ext k; exact (convBoltzmann_apply V (tupleSubConfig xs B.1) k b).symm

/-- Single-site convolutional Boltzmann identity $\psi(\delta_x, \mathbf n \mid \mathbf b) =
\varphi(\delta_x + \mathbf n \mid \mathbf b)$. -/
theorem convBoltzmann_diracConfig {X : Type*} (V : Potential X) (x : X) (n b : X →₀ ℕ) :
    convBoltzmann V (diracConfig x) n b = condUrsell V (diracConfig x + n) b := by
  have hd := congrFun (shiftDeriv_dirac_convLog x (h := fun k ↦ condBoltzmann V k b)
    (condBoltzmann_zero_left V b)) n
  rw [shiftDeriv_apply] at hd; rw [convBoltzmann_apply, ← hd, condUrsell_apply]

/-- Unconditional single-site identity $\psi(\delta_x, \mathbf n \mid 0) =
(D^x \varphi)(\mathbf n)$. -/
theorem convBoltzmann_diracConfig_zero {X : Type*} (V : Potential X) (x : X) (n : X →₀ ℕ) :
    convBoltzmann V (diracConfig x) n 0 = shiftDeriv (diracConfig x) (ursellFun V) n := by
  rw [convBoltzmann_diracConfig, shiftDeriv_apply, ursellFun_def]

private lemma sum_prod_zero_eq_ite {α : Type*} [DecidableEq α] (s : Finset (Finset α)) :
    (∑ h ∈ s, ∏ _e ∈ h, (0 : ℕ)) = if (∅ : Finset α) ∈ s then 1 else 0 := by
  simp_rw [Finset.prod_const, zero_pow_eq, Finset.card_eq_zero]; rw [Finset.sum_ite_eq']

private lemma existsUnique_discrete_univPartition (J : Type*) [Fintype J] :
    ∃! P : UnivPartition J, ∀ B ∈ partitionParts P, B.card = 1 := by
  classical
  have hsum := sum_hypergraphs_prod_eq_sum_univPartitions (V := J) (w := fun _ ↦ (0 : ℕ))
  have hlhs : ∑ h ∈ hypergraphs J, ∏ _e ∈ h, (0 : ℕ) = 1 := by
    rw [sum_prod_zero_eq_ite, ite_eq_left_iff]
    exact fun h ↦ absurd (mem_hypergraphs.mpr (by simp)) h
  have hblk : ∀ B : Finset J, B.Nonempty →
      (∑ hB ∈ clusterHypergraphs B, ∏ _e ∈ hB, (0 : ℕ)) = if B.card = 1 then 1 else 0 :=
    fun B hB ↦ by
      rw [sum_prod_zero_eq_ite]
      refine if_congr (mem_clusterHypergraphs.trans ⟨fun ⟨_, hconn⟩ ↦ ?_, fun hc ↦ ⟨by simp,
        @SimpleGraph.Connected.of_subsingleton _ _ ⟨⟨hB.choose, hB.choose_spec⟩⟩
          (Finset.card_le_one_iff_subsingleton_coe.mp hc.le)⟩⟩) rfl rfl
      have hle := Finset.card_le_one_iff_subsingleton_coe.mpr ⟨fun u v ↦ by
        cases ((primalSimpleGraph _).reachable_iff_reflTransGen u v).mp (hconn u v) with
        | refl => rfl | tail _ hadj => simp at hadj⟩
      have hpos := Finset.card_pos.mpr hB; lia
  have hrhs : ∑ P ∈ univPartitions J, ∏ B ∈ partitionParts P,
        ∑ hB ∈ clusterHypergraphs B, ∏ _e ∈ hB, (0 : ℕ) =
      ((univPartitions J).filter fun P ↦ ∀ B ∈ partitionParts P, B.card = 1).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.prod_congr rfl fun B hB ↦ hblk B (nonempty_of_mem_partitionParts hB)]
    split_ifs with hall
    · exact Finset.prod_eq_one fun B hB ↦ by simp [hall B hB]
    · push Not at hall; rcases hall with ⟨B, hB, hne⟩
      exact Finset.prod_eq_zero hB (by simp [hne])
  rw [hlhs, hrhs] at hsum
  obtain ⟨P, hP, huni⟩ := Finset.card_eq_one_iff_existsUnique.mp hsum.symm
  exact ⟨P, (Finset.mem_filter.mp hP).2,
    fun Q hQ ↦ huni Q (Finset.mem_filter.mpr ⟨mem_univPartitions Q, hQ⟩)⟩

/-- Hard-core clique shift-derivation identity
$D^{m \delta_x} \varphi(\bullet \mid \mathbf b) = (-1)^{m-1} (m-1)! \,
\psi(\delta_x, \bullet \mid \mathbf b)^{\ast m}$ for $m \ge 1$ under a simple potential. -/
theorem IsSimplePotential.shiftDeriv_nsmul_diracConfig_condUrsell {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) {m : ℕ} (hm : 1 ≤ m) (x : X) (b : X →₀ ℕ) :
    shiftDeriv (m • diracConfig x) (fun k ↦ condUrsell V k b) =
      fun k ↦ (-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ) *
        poissonConvPow (fun l ↦ convBoltzmann V (diracConfig x) l b) m k := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by lia⟩⟩
  let xs : Fin m → X := fun _ ↦ x
  rw [show m • diracConfig x = tupleConfig xs by
        rw [tupleConfig_def]; dsimp only [xs]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin],
    shiftDeriv_tupleConfig_condUrsell_eq_sum_univPartitions]
  obtain ⟨P₀, hP₀_one, hP₀_uni⟩ := existsUnique_discrete_univPartition (Fin m)
  have hP₀_card : (partitionParts P₀).card = m := by
    simpa using Finset.card_bij (s := partitionParts P₀) (t := (Finset.univ : Finset (Fin m)))
      (fun B hB ↦ (nonempty_of_mem_partitionParts hB).choose) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hB₁ _ hB₂ heq ↦ (existsUnique_mem_partitionParts P₀ _).unique
        ⟨hB₁, (nonempty_of_mem_partitionParts hB₁).choose_spec⟩
        ⟨hB₂, heq ▸ (nonempty_of_mem_partitionParts hB₂).choose_spec⟩)
      fun i _ ↦ by
        obtain ⟨B, ⟨hB, hiB⟩, _⟩ := existsUnique_mem_partitionParts P₀ i
        rcases Finset.card_eq_one.mp (hP₀_one B hB) with ⟨j, hj⟩
        exact ⟨B, hB, (Finset.mem_singleton.mp (hj ▸ (nonempty_of_mem_partitionParts
          hB).choose_spec)).trans (Finset.mem_singleton.mp (hj ▸ hiB)).symm⟩
  rw [Finset.sum_eq_single P₀]
  · rw [show (fun B : partitionParts P₀ ↦ fun k ↦ convBoltzmann V (tupleSubConfig xs B.1) k b) =
        fun _ : partitionParts P₀ ↦ fun k ↦ convBoltzmann V (diracConfig x) k b by
          funext B; rcases Finset.card_eq_one.mp (hP₀_one B.1 B.2) with ⟨i, hi⟩
          rw [hi, tupleSubConfig_def, Finset.sum_singleton],
      poissonConvPow_eq_poissonFinConv, Fintype.card_coe, hP₀_card]; rfl
  · intro P _ hne
    have hgt : ∃ B ∈ partitionParts P, 2 ≤ B.card := by
      by_contra hall; push Not at hall; refine hne (hP₀_uni P fun B hB ↦ ?_)
      have hpos := Finset.card_pos.mpr (nonempty_of_mem_partitionParts hB)
      have hlt := hall B hB; lia
    rcases hgt with ⟨B, hB, _⟩
    have hnot : ¬ IsCondSimpleConfig (tupleSubConfig xs B) b := fun hs ↦ by
      have hx := isSimpleConfig_iff.mp (isCondSimpleConfig_iff.mp hs).1 x
      rw [show tupleSubConfig xs B = B.card • diracConfig x by
            rw [tupleSubConfig_def]; dsimp only [xs]; rw [Finset.sum_const],
        Finsupp.smul_apply, smul_eq_mul, diracConfig_apply_self, mul_one] at hx; lia
    suffices h0 : poissonFinConv (fun C : partitionParts P ↦
        fun k ↦ convBoltzmann V (tupleSubConfig xs C.1) k b) = 0 by rw [h0, smul_zero]
    ext k; rw [poissonFinConv_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun ks _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨B, hB⟩ : partitionParts P))
        (hV.convBoltzmann_eq_zero_of_not_isCondSimpleConfig hnot _), mul_zero]
  · exact fun h ↦ absurd (mem_univPartitions P₀) h

end Papers.arxiv_2606_29404
