module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13320.BetaNatCells
public import Papers.arxiv_2608_13320.UniformAndQuestions

/-!
# Good Remainder in $\beta\mathbb{N}^*$, Candidate Witness $X_Y = \mathbb{N} \cup Y$, and Question 1

This module formalizes the Stone--Čech remainder analysis and conditional witness from Section 4
of David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique Size*
(`arXiv:2608.13320`), under standard Lean axioms.

On the Stone--Čech remainder $\omega^* = \beta\mathbb{N} \setminus \mathbb{N}$
(`Ultrafilter.remainderSet ℕ`), let $G \subseteq \omega^*$
(`Papers.arxiv_2608_13320.betaNatGoodRemainder`) be the set of free ultrafilters containing a
partial section of the triangular cell partition. For any $Y \subseteq \omega^*$, we form the
subspace $X_Y = \mathbb{N} \cup Y \subseteq \beta\mathbb{N}$
(`Papers.arxiv_2608_13320.betaNatCandidateSet`) equipped with the restricted closure relation
$R_Y = \overline{R_0} \cap X_Y^2$ (`Papers.arxiv_2608_13320.betaNatCandidateRel`). We prove:
1. $G$ is open, dense, and nonempty in $\omega^*$, while its complement $\omega^* \setminus G$ is
   nonempty, closed, and nowhere dense; moreover, any $Y \subseteq \omega^*$ meeting every basic
   clopen $\{u \in \omega^* \mid S \in u\}$ indexed by an infinite partial section $S$ is dense in
   $\omega^*$
   (`Papers.arxiv_2608_13320.dense_of_forall_infinite_isNatPartialSection_inter_nonempty`).
2. For every $Y \subseteq G$, $X_Y$ is separable and Hausdorff, and $R_Y$ is a closed orthogonality
   relation on $X_Y$ whose cliques are finite yet unbounded in size.
3. If in addition $Y$ is dense in $\omega^*$ (or meets the infinite-partial-section clopen skeleton)
   and countably compact, then $X_Y$ is countably compact, resolving Question 1 positively
   (`hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder` and
   `countablyCompactUnboundedCliquesQuestion_of_exists_skeleton_goodRemainder`).
4. Sharpness benchmarks: $Y = \omega^*$ violates irreflexivity of $R_Y$, while $Y = \emptyset$
   violates countable compactness of $X_Y$.

## Main declarations

- `Papers.arxiv_2608_13320.betaNatGoodRemainder`,
  `Papers.arxiv_2608_13320.mem_betaNatGoodRemainder_iff_notMem_closure_diag`,
  `Papers.arxiv_2608_13320.isOpen_betaNatGoodRemainder`,
  `Papers.arxiv_2608_13320.dense_of_forall_infinite_isNatPartialSection_inter_nonempty`,
  `Papers.arxiv_2608_13320.dense_betaNatGoodRemainder`,
  `Papers.arxiv_2608_13320.nonempty_compl_betaNatGoodRemainder`,
  `Papers.arxiv_2608_13320.isNowhereDense_compl_betaNatGoodRemainder`: topological structure of
  the good remainder $G \subseteq \omega^*$ and its clopen-skeleton density criterion.
- `Papers.arxiv_2608_13320.betaNatCandidateSet`,
  `Papers.arxiv_2608_13320.separableSpace_betaNatCandidateSet`,
  `Papers.arxiv_2608_13320.betaNatCandidateRel`,
  `Papers.arxiv_2608_13320.isClosedOrthogonality_betaNatCandidateRel`,
  `Papers.arxiv_2608_13320.not_hasBoundedCliques_betaNatCandidateRel`,
  `Papers.arxiv_2608_13320.countablyCompactSpace_betaNatCandidateSet`,
  `Papers.arxiv_2608_13320.not_boundedCliqueSpace_betaNatCandidateSet`,
  `Papers.arxiv_2608_13320.finiteCliqueSpace_betaNatCandidateSet`: properties of the candidate
  witness $X_Y = \mathbb{N} \cup Y$.
- Conditional positive answers to Question 1 (in `Papers.arxiv_2608_13320`):
  `hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder`,
  `countablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder`,
  `hausdorffCountablyCompactUnboundedCliquesQuestion_of_skeleton_goodRemainder`,
  `countablyCompactUnboundedCliquesQuestion_of_exists_skeleton_goodRemainder`.
- `Papers.arxiv_2608_13320.not_isClosedOrthogonality_betaNatCandidateRel_univ`,
  `Papers.arxiv_2608_13320.not_countablyCompactSpace_betaNatCandidateSet_empty`: sharpness
  benchmarks at $Y = \omega^*$ and $Y = \emptyset$.

## Source correspondence

- Section 4, good remainder $G \subseteq \omega^*$ and clopen-skeleton density criterion:
  `betaNatGoodRemainder`, `mem_betaNatGoodRemainder_iff_notMem_closure_diag`,
  `isOpen_betaNatGoodRemainder`, `dense_of_forall_infinite_isNatPartialSection_inter_nonempty`,
  `dense_betaNatGoodRemainder`, `nonempty_betaNatGoodRemainder`,
  `nonempty_compl_betaNatGoodRemainder`, `isClosed_compl_betaNatGoodRemainder`,
  `isNowhereDense_compl_betaNatGoodRemainder`.
- Section 4, conditional witness $X := \omega \cup Y$ for Question 1:
  `betaNatCandidateSet`, `separableSpace_betaNatCandidateSet`, `betaNatCandidateRel`,
  `isClosedOrthogonality_betaNatCandidateRel`, `not_hasBoundedCliques_betaNatCandidateRel`,
  `not_boundedCliqueSpace_betaNatCandidateSet`, `countablyCompactSpace_betaNatCandidateSet`,
  `finiteCliqueSpace_betaNatCandidateSet`,
  `hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder`,
  `countablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder`,
  `hausdorffCountablyCompactUnboundedCliquesQuestion_of_skeleton_goodRemainder`,
  `countablyCompactUnboundedCliquesQuestion_of_exists_skeleton_goodRemainder`.
- Section 4, boundary cases $Y = \omega^*$ and $Y = \emptyset$:
  `not_isClosedOrthogonality_betaNatCandidateRel_univ`,
  `not_countablyCompactSpace_betaNatCandidateSet_empty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Topological properties of the good remainder $G \subseteq \omega^*$ -/

section GoodRemainder

/-- The *good remainder* $G \subseteq \beta\mathbb{N}^*$, consisting of free ultrafilters on
$\mathbb{N}$ that contain a partial section of the triangular cell partition. -/
def betaNatGoodRemainder : Set ↥(Ultrafilter.remainderSet ℕ) :=
  {u | ∃ S ∈ (u.1 : Filter ℕ), IsNatPartialSection S}

lemma betaNatGoodRemainder_def :
    betaNatGoodRemainder = {u | ∃ S ∈ (u.1 : Filter ℕ), IsNatPartialSection S} := by rfl

@[simp, grind =]
theorem mem_betaNatGoodRemainder_iff {u : ↥(Ultrafilter.remainderSet ℕ)} :
    u ∈ betaNatGoodRemainder ↔ ∃ S ∈ (u.1 : Filter ℕ), IsNatPartialSection S := by rfl

/-- A free ultrafilter $u \in \beta\mathbb{N}^*$ lies in `betaNatGoodRemainder` if and only if
$(u, u) \notin \overline{\mathrm{betaNatCellRel}}$. -/
theorem mem_betaNatGoodRemainder_iff_notMem_closure_diag {u : ↥(Ultrafilter.remainderSet ℕ)} :
    u ∈ betaNatGoodRemainder ↔ (u.1, u.1) ∉ closure betaNatCellRel := by
  rw [mem_closure_betaNatCellRel_diag_iff, not_not, mem_betaNatGoodRemainder_iff]

/-- The good remainder `betaNatGoodRemainder` is open in `Ultrafilter.remainderSet ℕ`. -/
theorem isOpen_betaNatGoodRemainder : IsOpen betaNatGoodRemainder := by
  have heq : betaNatGoodRemainder =
      ⋃ (S : Set ℕ) (_ : IsNatPartialSection S),
        Subtype.val ⁻¹' {u : Ultrafilter ℕ | S ∈ (u : Filter ℕ)} := by
    ext u
    simp only [mem_betaNatGoodRemainder_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq,
      exists_prop, and_comm]
  rw [heq]
  exact isOpen_iUnion fun S ↦ isOpen_iUnion fun _ ↦
    (ultrafilter_isOpen_basic S).preimage continuous_subtype_val

/-- Clopen-skeleton density criterion on $\beta\mathbb{N}^*$: a set $Y \subseteq \beta\mathbb{N}^*$
is dense as soon as $Y$ meets `{u | S ∈ u}` for every infinite partial section $S$. -/
theorem dense_of_forall_infinite_isNatPartialSection_inter_nonempty
    {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    (hY : ∀ S : Set ℕ, S.Infinite → IsNatPartialSection S →
      (Y ∩ {u | S ∈ (u.1 : Filter ℕ)}).Nonempty) :
    Dense Y := by
  refine dense_iff_inter_open.mpr fun U hUo ⟨u₀, hu₀U⟩ ↦ ?_
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨_, ⟨B, rfl⟩, hBu₀, hBV⟩ :=
    ultrafilterBasis_is_basis.mem_nhds_iff.mp (hVo.mem_nhds hu₀U)
  have hBinf : B.Infinite := fun hBfin ↦
    Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp u₀.2 B hBfin hBu₀
  obtain ⟨S, hSB, hSinf, hSpart⟩ := exists_infinite_isNatPartialSection_subset hBinf
  obtain ⟨y, hyY, hyS⟩ := hY S hSinf hSpart
  exact ⟨y, hBV (Filter.mem_of_superset hyS hSB), hyY⟩

private lemma exists_mem_remainderSet_of_infinite {B : Set ℕ} (hB : B.Infinite) :
    ∃ u : ↥(Ultrafilter.remainderSet ℕ), B ∈ (u.1 : Filter ℕ) := by
  have hne : (Filter.cofinite ⊓ 𝓟 B).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
      obtain ⟨x, hxB, hxnot⟩ := (hB.sdiff (Filter.mem_cofinite.mp hA)).nonempty
      exact ⟨x, not_not.mp hxnot, hxB⟩
  let u : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite ⊓ 𝓟 B)
  have huL : (u : Filter ℕ) ≤ Filter.cofinite ⊓ 𝓟 B := Ultrafilter.of_le _
  have hurem : u ∈ Ultrafilter.remainderSet ℕ :=
    ultrafilter_mem_remainderSet_iff_le_cofinite.mpr (huL.trans inf_le_left)
  exact ⟨⟨u, hurem⟩, Filter.le_principal_iff.mp (huL.trans inf_le_right)⟩

/-- The good remainder `betaNatGoodRemainder` is dense in `Ultrafilter.remainderSet ℕ`. -/
theorem dense_betaNatGoodRemainder : Dense betaNatGoodRemainder := by
  refine dense_of_forall_infinite_isNatPartialSection_inter_nonempty fun S hSinf hSpart ↦ ?_
  obtain ⟨u, hSu⟩ := exists_mem_remainderSet_of_infinite hSinf
  exact ⟨u, mem_betaNatGoodRemainder_iff.mpr ⟨S, hSu, hSpart⟩, hSu⟩

/-- The good remainder `betaNatGoodRemainder` is nonempty. -/
theorem nonempty_betaNatGoodRemainder : betaNatGoodRemainder.Nonempty := by
  have : Nonempty ↥(Ultrafilter.remainderSet ℕ) :=
    (Ultrafilter.remainderSet_nonempty ℕ).to_subtype
  exact dense_betaNatGoodRemainder.nonempty

/-- The complement `betaNatGoodRemainderᶜ` in $\beta\mathbb{N}^*$ is nonempty. -/
theorem nonempty_compl_betaNatGoodRemainder : (betaNatGoodRemainderᶜ).Nonempty := by
  classical
  let 𝒢 : Set (Set ℕ) := (compl : Set ℕ → Set ℕ) '' {S : Set ℕ | IsNatPartialSection S}
  have hne : (Filter.generate 𝒢).NeBot := by
    refine Filter.generate_neBot_iff.mpr fun f hfsub hffin ↦ ?_
    let ℱ : Finset (Set ℕ) := (hffin.image compl).toFinset
    have hℱpart : ∀ S ∈ ℱ, IsNatPartialSection S := by
      intro S hS
      obtain ⟨A, hAf, hAS⟩ := (Set.mem_image _ _ _).mp ((Set.Finite.mem_toFinset _).mp hS)
      obtain ⟨T, hTpart, rfl⟩ := hfsub hAf
      rw [← hAS, compl_compl]
      exact hTpart
    let n := ℱ.card
    let C : Finset ℕ := (finite_natTriangularCell n).toFinset
    have hCcard : C.card = n + 1 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_natTriangularCell]
    let U : Finset ℕ := ℱ.biUnion fun S ↦
      ((finite_natTriangularCell n).subset (Set.inter_subset_right (s := S))).toFinset
    have hUcard : U.card ≤ n := by
      calc U.card
          ≤ ∑ S ∈ ℱ, (((finite_natTriangularCell n).subset
              (Set.inter_subset_right (s := S))).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ ℱ, 1 := by
            refine Finset.sum_le_sum fun S hS ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_
            exact (hℱpart S hS).subsingleton n ((Set.Finite.mem_toFinset _).mp ha)
              ((Set.Finite.mem_toFinset _).mp hb)
        _ = n := by simp [n]
    have hCU : (C \ U).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hle := Finset.card_le_card hempty
      omega
    obtain ⟨x, hxCU⟩ := hCU
    obtain ⟨hxC, hxnotU⟩ := Finset.mem_sdiff.mp hxCU
    have hxCell : x ∈ natTriangularCell n := (Set.Finite.mem_toFinset _).mp hxC
    refine ⟨x, Set.mem_sInter.mpr fun A hAf ↦ ?_⟩
    have hAc : Aᶜ ∈ ℱ :=
      (Set.Finite.mem_toFinset _).mpr (Set.mem_image_of_mem compl hAf)
    by_contra hxnotA
    refine hxnotU (Finset.mem_biUnion.mpr ⟨Aᶜ, hAc, ?_⟩)
    exact (Set.Finite.mem_toFinset _).mpr ⟨hxnotA, hxCell⟩
  let u : Ultrafilter ℕ := Ultrafilter.of (Filter.generate 𝒢)
  have huL : (u : Filter ℕ) ≤ Filter.generate 𝒢 := Ultrafilter.of_le _
  have hcompl_mem : ∀ S : Set ℕ, IsNatPartialSection S → Sᶜ ∈ (u : Filter ℕ) :=
    fun S hS ↦ huL (Filter.mem_generate_of_mem ⟨S, hS, rfl⟩)
  have hurem : u ∈ Ultrafilter.remainderSet ℕ :=
    Ultrafilter.mem_remainderSet_iff.mpr fun m hm ↦
      compl_notMem (hm ▸ Ultrafilter.mem_pure.mpr rfl)
        (hcompl_mem {m} (isNatPartialSection_singleton m))
  refine ⟨⟨u, hurem⟩, fun hgood ↦ ?_⟩
  obtain ⟨S, hSu, hSpart⟩ := mem_betaNatGoodRemainder_iff.mp hgood
  exact compl_notMem hSu (hcompl_mem S hSpart)

/-- The complement `betaNatGoodRemainderᶜ` is closed in `Ultrafilter.remainderSet ℕ`. -/
theorem isClosed_compl_betaNatGoodRemainder : IsClosed (betaNatGoodRemainderᶜ) :=
  isOpen_betaNatGoodRemainder.isClosed_compl

/-- The complement `betaNatGoodRemainderᶜ` is nowhere dense in `Ultrafilter.remainderSet ℕ`. -/
theorem isNowhereDense_compl_betaNatGoodRemainder : IsNowhereDense (betaNatGoodRemainderᶜ) :=
  (isClosed_compl_and_isNowhereDense_compl.mpr
    ⟨isOpen_betaNatGoodRemainder, dense_betaNatGoodRemainder⟩).2

end GoodRemainder

/-! ### 2. Candidate witness $X := \mathbb{N} \cup Y$ and conditional positive resolution -/

section CandidateWitness

/-- For a subset $Y \subseteq \beta\mathbb{N}^*$ of the Stone--Čech remainder, the candidate
subspace $X_Y := \mathrm{range}(\mathrm{pure}) \cup Y \subseteq \beta\mathbb{N}$. -/
def betaNatCandidateSet (Y : Set ↥(Ultrafilter.remainderSet ℕ)) : Set (Ultrafilter ℕ) :=
  Set.range (pure : ℕ → Ultrafilter ℕ) ∪ Subtype.val '' Y

lemma betaNatCandidateSet_def (Y : Set ↥(Ultrafilter.remainderSet ℕ)) :
    betaNatCandidateSet Y = Set.range (pure : ℕ → Ultrafilter ℕ) ∪ Subtype.val '' Y := by rfl

@[simp, grind =]
theorem mem_betaNatCandidateSet_iff {Y : Set ↥(Ultrafilter.remainderSet ℕ)} {u : Ultrafilter ℕ} :
    u ∈ betaNatCandidateSet Y ↔
      u ∈ Set.range (pure : ℕ → Ultrafilter ℕ) ∨ u ∈ Subtype.val '' Y := by rfl

/-- Every principal ultrafilter `pure m` belongs to `betaNatCandidateSet Y`. -/
theorem pure_mem_betaNatCandidateSet (Y : Set ↥(Ultrafilter.remainderSet ℕ)) (m : ℕ) :
    (pure m : Ultrafilter ℕ) ∈ betaNatCandidateSet Y :=
  mem_betaNatCandidateSet_iff.mpr (Or.inl (Set.mem_range_self m))

/-- Every point $y \in Y$ coerces into `betaNatCandidateSet Y`. -/
theorem coe_mem_betaNatCandidateSet {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    {y : ↥(Ultrafilter.remainderSet ℕ)} (hy : y ∈ Y) :
    (y : Ultrafilter ℕ) ∈ betaNatCandidateSet Y :=
  Or.inr ⟨y, hy, rfl⟩

/-- Every candidate subspace `betaNatCandidateSet Y` is separable (with dense countable subset
given by the principal ultrafilters). -/
theorem separableSpace_betaNatCandidateSet (Y : Set ↥(Ultrafilter.remainderSet ℕ)) :
    SeparableSpace ↥(betaNatCandidateSet Y) := by
  let f : ℕ → ↥(betaNatCandidateSet Y) := fun m ↦ ⟨pure m, pure_mem_betaNatCandidateSet Y m⟩
  refine ⟨⟨Set.range f, Set.countable_range f, fun x ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_⟩⟩
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨u, huV, m, rfl⟩ := mem_closure_iff.mp (denseRange_pure x.1) V hVo hxU
  exact ⟨f m, huV, Set.mem_range_self m⟩

/-- Restriction of $\overline{\mathrm{betaNatCellRel}} \subseteq \beta\mathbb{N} \times
\beta\mathbb{N}$ to the candidate subspace `betaNatCandidateSet Y`. -/
def betaNatCandidateRel (Y : Set ↥(Ultrafilter.remainderSet ℕ)) :
    Set (↥(betaNatCandidateSet Y) × ↥(betaNatCandidateSet Y)) :=
  Prod.map Subtype.val Subtype.val ⁻¹' closure betaNatCellRel

lemma betaNatCandidateRel_def (Y : Set ↥(Ultrafilter.remainderSet ℕ)) :
    betaNatCandidateRel Y = Prod.map Subtype.val Subtype.val ⁻¹' closure betaNatCellRel := by rfl

@[simp, grind =]
theorem mem_betaNatCandidateRel_iff {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    {p : ↥(betaNatCandidateSet Y) × ↥(betaNatCandidateSet Y)} :
    p ∈ betaNatCandidateRel Y ↔ (p.1.1, p.2.1) ∈ closure betaNatCellRel := by rfl

/-- Whenever $Y \subseteq \mathrm{betaNatGoodRemainder}$, `betaNatCandidateRel Y` is a closed
orthogonality relation on `betaNatCandidateSet Y`. -/
theorem isClosedOrthogonality_betaNatCandidateRel {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    (hYG : Y ⊆ betaNatGoodRemainder) :
    IsClosedOrthogonality (betaNatCandidateRel Y) := by
  refine isClosedOrthogonality_iff.mpr
    ⟨isClosed_closure.preimage (continuous_subtype_val.prodMap continuous_subtype_val),
      isOrthogonalityRel_iff.mpr ⟨fun x hxx ↦ ?_, fun _ _ hxy ↦
        mem_betaNatCandidateRel_iff.mpr
          (isSymmetric_closure_betaNatCellRel (mem_betaNatCandidateRel_iff.mp hxy))⟩⟩
  have hnot := mem_closure_betaNatCellRel_diag_iff.mp (mem_betaNatCandidateRel_iff.mp hxx)
  rcases mem_betaNatCandidateSet_iff.mp x.2 with ⟨m, hm⟩ | ⟨y, hyY, hy⟩
  · exact hnot ⟨{m}, hm ▸ Ultrafilter.mem_pure.mpr rfl, isNatPartialSection_singleton m⟩
  · obtain ⟨S, hSy, hSpart⟩ := mem_betaNatGoodRemainder_iff.mp (hYG hyY)
    exact hnot ⟨S, hy ▸ hSy, hSpart⟩

/-- For every subset $Y \subseteq \beta\mathbb{N}^*$, `betaNatCandidateRel Y` has cliques of every
finite size (given by the embedded triangular cells) and hence fails `HasBoundedCliques`. -/
theorem not_hasBoundedCliques_betaNatCandidateRel (Y : Set ↥(Ultrafilter.remainderSet ℕ)) :
    ¬ HasBoundedCliques (betaNatCandidateRel Y) := by
  intro hbounded
  obtain ⟨n, hn⟩ := hasBoundedCliques_iff.mp hbounded
  let f : ℕ → ↥(betaNatCandidateSet Y) := fun m ↦ ⟨pure m, pure_mem_betaNatCandidateSet Y m⟩
  have hfinj : Injective f :=
    fun _ _ h ↦ Ultrafilter.pure_injective (congrArg Subtype.val h)
  have hclique : IsRelClique (betaNatCandidateRel Y) (f '' natTriangularCell n) := by
    refine isRelClique_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congrArg f h)
    have hidx : natCellIndex a = natCellIndex b :=
      (mem_natTriangularCell_iff_natCellIndex_eq.mp ha).trans
        (mem_natTriangularCell_iff_natCellIndex_eq.mp hb).symm
    have hmem : (pure a, pure b) ∈ betaNatCellRel :=
      mem_betaNatCellRel_iff.mpr ⟨a, b, hab, hidx, rfl⟩
    exact mem_betaNatCandidateRel_iff.mpr (subset_closure hmem)
  have hle := hn (f '' natTriangularCell n) hclique
  rw [hfinj.encard_image, encard_natTriangularCell] at hle
  have hlt : (n : ℕ∞) < (n : ℕ∞) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
  exact not_le_of_gt hlt hle

/-- Whenever $Y \subseteq \mathrm{betaNatGoodRemainder}$, the candidate subspace
`betaNatCandidateSet Y` does not satisfy `BoundedCliqueSpace`. -/
theorem not_boundedCliqueSpace_betaNatCandidateSet {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    (hYG : Y ⊆ betaNatGoodRemainder) :
    ¬ BoundedCliqueSpace ↥(betaNatCandidateSet Y) :=
  fun h ↦ not_hasBoundedCliques_betaNatCandidateRel Y
    (boundedCliqueSpace_iff.mp h (isClosedOrthogonality_betaNatCandidateRel hYG))

/-- Whenever $Y$ is dense in $\beta\mathbb{N}^*$ and `CountablyCompactSpace ↥Y` holds, the candidate
subspace `betaNatCandidateSet Y` is countably compact. -/
theorem countablyCompactSpace_betaNatCandidateSet {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    (hYdense : Dense Y) [CountablyCompactSpace ↥Y] :
    CountablyCompactSpace ↥(betaNatCandidateSet Y) := by
  refine omegaLimitPointCompactSpace_iff_countablyCompactSpace.mp
    (omegaLimitPointCompactSpace_iff.mpr fun E hE ↦ ?_)
  let E₀ : Set (Ultrafilter ℕ) := Subtype.val '' E
  have hE₀inf : E₀.Infinite := hE.image Subtype.val_injective.injOn
  have hE₀union : E₀ = (E₀ ∩ Set.range (pure : ℕ → Ultrafilter ℕ)) ∪ (E₀ ∩ Subtype.val '' Y) := by
    ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ hu.elim And.left And.left⟩
    obtain ⟨x, hxE, rfl⟩ := hu
    rcases mem_betaNatCandidateSet_iff.mp x.2 with hpure | hYmem
    · exact Or.inl ⟨⟨x, hxE, rfl⟩, hpure⟩
    · exact Or.inr ⟨⟨x, hxE, rfl⟩, hYmem⟩
  have hor : (E₀ ∩ Set.range (pure : ℕ → Ultrafilter ℕ)).Infinite ∨
      (E₀ ∩ Subtype.val '' Y).Infinite := by
    by_contra! hboth
    exact hE₀inf (hE₀union ▸ hboth.1.union hboth.2)
  rcases hor with hpure_inf | hY_inf
  · let B : Set ℕ := (pure : ℕ → Ultrafilter ℕ) ⁻¹' E₀
    have hBimg : (pure : ℕ → Ultrafilter ℕ) '' B = E₀ ∩ Set.range pure :=
      Set.image_preimage_eq_inter_range
    have hBinf : B.Infinite := fun hBfin ↦ hpure_inf (hBimg ▸ hBfin.image pure)
    let W : Set ↥(Ultrafilter.remainderSet ℕ) := {u | B ∈ (u.1 : Filter ℕ)}
    have hWo : IsOpen W := (ultrafilter_isOpen_basic B).preimage continuous_subtype_val
    obtain ⟨u₀, hu₀B⟩ := exists_mem_remainderSet_of_infinite hBinf
    obtain ⟨y, hyB, hyY⟩ := hYdense.inter_open_nonempty W hWo ⟨u₀, hu₀B⟩
    refine ⟨⟨y.1, coe_mem_betaNatCandidateSet hyY⟩, isOmegaLimitPt_subtype_image_iff.mpr ?_⟩
    refine (isOmegaLimitPt_iff.mpr fun U hUo hyU ↦ ?_).mono
      (hBimg.trans_subset Set.inter_subset_left)
    obtain ⟨_, ⟨C, rfl⟩, hCy, hCU⟩ :=
      ultrafilterBasis_is_basis.mem_nhds_iff.mp (hUo.mem_nhds hyU)
    have hCBinf : (C ∩ B).Infinite := fun hfin ↦
      Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp y.2 (C ∩ B) hfin
        (Filter.inter_mem hCy hyB)
    refine (hCBinf.image Ultrafilter.pure_injective.injOn).mono ?_
    rintro _ ⟨m, ⟨hmC, hmB⟩, rfl⟩
    exact ⟨hCU (Ultrafilter.mem_pure.mpr hmC), Set.mem_image_of_mem pure hmB⟩
  · let embY : ↥Y → Ultrafilter ℕ := fun z ↦ z.1.1
    have hembY : IsEmbedding embY := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hrngY : Set.range embY = Subtype.val '' Y := by
      ext u
      simp [embY]
    let D : Set ↥Y := embY ⁻¹' E₀
    have hDimg : embY '' D = E₀ ∩ Subtype.val '' Y := by
      rw [Set.image_preimage_eq_inter_range, hrngY]
    have hDinf : D.Infinite := fun hDfin ↦ hY_inf (hDimg ▸ hDfin.image embY)
    have : OmegaLimitPointCompactSpace ↥Y :=
      omegaLimitPointCompactSpace_of_countablyCompactSpace
    obtain ⟨z, hz⟩ := OmegaLimitPointCompactSpace.exists_isOmegaLimitPt D hDinf
    refine ⟨⟨z.1.1, coe_mem_betaNatCandidateSet z.2⟩, isOmegaLimitPt_subtype_image_iff.mpr ?_⟩
    exact ((isOmegaLimitPt_image_iff_of_isEmbedding hembY).mp hz).mono
      (hDimg.trans_subset Set.inter_subset_left)

/-- Whenever $Y$ is dense in $\beta\mathbb{N}^*$ and `CountablyCompactSpace ↥Y` holds, the candidate
subspace `betaNatCandidateSet Y` satisfies `FiniteCliqueSpace`. -/
theorem finiteCliqueSpace_betaNatCandidateSet {Y : Set ↥(Ultrafilter.remainderSet ℕ)}
    (hYdense : Dense Y) [CountablyCompactSpace ↥Y] :
    FiniteCliqueSpace ↥(betaNatCandidateSet Y) :=
  have : CountablyCompactSpace ↥(betaNatCandidateSet Y) :=
    countablyCompactSpace_betaNatCandidateSet hYdense
  inferInstance

/-- Conditional positive resolution of `HausdorffCountablyCompactUnboundedCliquesQuestion.{0}`:
if $\beta\mathbb{N}^*$ contains a dense countably compact subset $Y \subseteq G$, then
$X_Y = \mathbb{N} \cup Y$ is a Hausdorff countably compact space carrying a closed orthogonality
relation with finite but unbounded cliques. -/
theorem hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder :
    (∃ Y : Set ↥(Ultrafilter.remainderSet ℕ),
      Y ⊆ betaNatGoodRemainder ∧ Dense Y ∧ CountablyCompactSpace ↥Y) →
    HausdorffCountablyCompactUnboundedCliquesQuestion.{0} := by
  rintro ⟨Y, hYG, hYdense, hYcc⟩
  have : CountablyCompactSpace ↥Y := hYcc
  have hcc : CountablyCompactSpace ↥(betaNatCandidateSet Y) :=
    countablyCompactSpace_betaNatCandidateSet hYdense
  have hfc : FiniteCliqueSpace ↥(betaNatCandidateSet Y) :=
    finiteCliqueSpace_betaNatCandidateSet hYdense
  have hR : IsClosedOrthogonality (betaNatCandidateRel Y) :=
    isClosedOrthogonality_betaNatCandidateRel hYG
  exact hausdorffCountablyCompactUnboundedCliquesQuestion_iff.mpr
    ⟨↥(betaNatCandidateSet Y), inferInstance, inferInstance, hcc, betaNatCandidateRel Y, hR,
      finiteCliqueSpace_iff.mp hfc hR, not_hasBoundedCliques_betaNatCandidateRel Y⟩

/-- Conditional positive resolution of `CountablyCompactUnboundedCliquesQuestion.{0}` from a dense
countably compact subset $Y \subseteq G$. -/
theorem countablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder :
    (∃ Y : Set ↥(Ultrafilter.remainderSet ℕ),
      Y ⊆ betaNatGoodRemainder ∧ Dense Y ∧ CountablyCompactSpace ↥Y) →
    CountablyCompactUnboundedCliquesQuestion.{0} := by
  intro hex
  obtain ⟨X, tX, hT2, hcc, R, hR, hfin, hunb⟩ :=
    hausdorffCountablyCompactUnboundedCliquesQuestion_iff.mp
      (hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder hex)
  let _ : TopologicalSpace X := tX
  have : T2Space X := hT2
  exact countablyCompactUnboundedCliquesQuestion_iff.mpr
    ⟨X, tX, inferInstance, hcc, R, hR, hfin, hunb⟩

/-- Clopen-skeleton conditional positive resolution of
`HausdorffCountablyCompactUnboundedCliquesQuestion.{0}`: it suffices that a countably compact
subset $Y \subseteq G$ meet `{u | S ∈ u}` for every infinite partial section $S$. -/
theorem hausdorffCountablyCompactUnboundedCliquesQuestion_of_skeleton_goodRemainder :
    (∃ Y : Set ↥(Ultrafilter.remainderSet ℕ),
      Y ⊆ betaNatGoodRemainder ∧
      (∀ S : Set ℕ, S.Infinite → IsNatPartialSection S →
        (Y ∩ {u | S ∈ (u.1 : Filter ℕ)}).Nonempty) ∧
      CountablyCompactSpace ↥Y) →
    HausdorffCountablyCompactUnboundedCliquesQuestion.{0} := by
  rintro ⟨Y, hYG, hYskel, hYcc⟩
  exact hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder
    ⟨Y, hYG, dense_of_forall_infinite_isNatPartialSection_inter_nonempty hYskel, hYcc⟩

/-- Clopen-skeleton conditional positive resolution of
`CountablyCompactUnboundedCliquesQuestion.{0}`: it suffices that a countably compact subset
$Y \subseteq G$ meet `{u | S ∈ u}` for every infinite partial section $S$. -/
theorem countablyCompactUnboundedCliquesQuestion_of_exists_skeleton_goodRemainder :
    (∃ Y : Set ↥(Ultrafilter.remainderSet ℕ),
      Y ⊆ betaNatGoodRemainder ∧
      (∀ S : Set ℕ, S.Infinite → IsNatPartialSection S →
        (Y ∩ {u | S ∈ (u.1 : Filter ℕ)}).Nonempty) ∧
      CountablyCompactSpace ↥Y) →
    CountablyCompactUnboundedCliquesQuestion.{0} := by
  rintro ⟨Y, hYG, hYskel, hYcc⟩
  exact countablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder
    ⟨Y, hYG, dense_of_forall_infinite_isNatPartialSection_inter_nonempty hYskel, hYcc⟩

end CandidateWitness

/-! ### 3. Sharpness benchmarks on `betaNatCandidateSet` and `betaNatCandidateRel` -/

section SharpnessBenchmarks

/-- Sharpness of $Y \subseteq \mathrm{betaNatGoodRemainder}$: on $Y = \mathrm{univ}$ (all of
$\beta\mathbb{N}^*$, which is compact and dense), `betaNatCandidateRel Set.univ` fails irreflexivity
and hence is not a closed orthogonality relation. -/
theorem not_isClosedOrthogonality_betaNatCandidateRel_univ :
    ¬ IsClosedOrthogonality (betaNatCandidateRel Set.univ) := by
  intro hR
  obtain ⟨u, hu⟩ := nonempty_compl_betaNatGoodRemainder
  have hdiag : (u.1, u.1) ∈ closure betaNatCellRel :=
    not_not.mp ((mem_betaNatGoodRemainder_iff_notMem_closure_diag (u := u)).not.mp hu)
  let x : ↥(betaNatCandidateSet Set.univ) := ⟨u.1, coe_mem_betaNatCandidateSet (Set.mem_univ u)⟩
  exact hR.irrefl x (mem_betaNatCandidateRel_iff.mpr hdiag)

/-- Sharpness of `Dense Y`: on $Y = \emptyset \subseteq \mathrm{betaNatGoodRemainder}$,
`betaNatCandidateSet ∅` fails countable compactness. -/
theorem not_countablyCompactSpace_betaNatCandidateSet_empty :
    ¬ CountablyCompactSpace ↥(betaNatCandidateSet ∅) := by
  intro hcc
  have : CountablyCompactSpace ↥(betaNatCandidateSet ∅) := hcc
  have hfc : FiniteCliqueSpace ↥(betaNatCandidateSet ∅) := inferInstance
  let f : ℕ → ↥(betaNatCandidateSet ∅) := fun m ↦ ⟨pure m, pure_mem_betaNatCandidateSet ∅ m⟩
  have hsurj : Surjective f := by
    rintro ⟨u, hu⟩
    rcases mem_betaNatCandidateSet_iff.mp hu with ⟨m, rfl⟩ | ⟨_, hy, _⟩
    · exact ⟨m, rfl⟩
    · exact False.elim hy
  have hdisc : DiscreteTopology ↥(betaNatCandidateSet ∅) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    obtain ⟨m, rfl⟩ := hsurj x
    have heq : ({f m} : Set ↥(betaNatCandidateSet ∅)) =
        Subtype.val ⁻¹' {u : Ultrafilter ℕ | {m} ∈ (u : Filter ℕ)} := by
      ext z
      obtain ⟨n, rfl⟩ := hsurj z
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq, f]
      exact ⟨fun h ↦ by cases Ultrafilter.pure_injective (congrArg Subtype.val h); simp,
        fun h ↦ Subtype.ext (congrArg pure (Ultrafilter.mem_pure.mp h))⟩
    rw [heq]
    exact (ultrafilter_isOpen_basic {m}).preimage continuous_subtype_val
  have hfinj : Injective f := fun _ _ h ↦ Ultrafilter.pure_injective (congrArg Subtype.val h)
  have : Infinite ↥(betaNatCandidateSet ∅) := Infinite.of_injective f hfinj
  have hcl : IsClosedOrthogonality (Set.univ : Set ↥(betaNatCandidateSet ∅)).offDiag :=
    isClosedOrthogonality_iff.mpr ⟨isClosed_discrete _,
      isOrthogonalityRel_iff.mpr ⟨fun _ h ↦ h.2.2 rfl, fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩⟩
  exact Set.infinite_univ (hasFiniteCliques_iff.mp (finiteCliqueSpace_iff.mp hfc hcl) Set.univ
    (isRelClique_iff_offDiag_subset.mpr Subset.rfl))

end SharpnessBenchmarks

end Papers.arxiv_2608_13320

end
