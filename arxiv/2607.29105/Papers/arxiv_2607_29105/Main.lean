module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "The N-Prime Graph
   Question is equivalent to the Prime Graph Question", arXiv:2607.29105,
   https://arxiv.org/abs/2607.29105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29105.Transfer

/-!
# The Exact Arc Formula and Equivalence of NPQ and PQ

This module formalizes Section 4, **Theorem 1.1** (`thm:main`: `eq:identity` and
`eq:equivalence`), and **Corollary 1.2** (`cor:counterexample`) of Brecht F. Verbeken,
*The $N$-Prime Graph Question is equivalent to the Prime Graph Question* (`arXiv:2607.29105`),
together with concrete finite-group witnesses on `Equiv.Perm (Fin 3)` and
`Multiplicative (ZMod 6)` and all finite commutative groups, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2607_29105.normalizedUnitsOfHom`,
  `Papers.arxiv_2607_29105.normalizedUnitsOfHom_injective`:
  the canonical embedding $G \hookrightarrow V(\mathbb{Z}G)$.
- `Papers.arxiv_2607_29105.arcSet_nPrimeGraph_subset_normalizedUnitsNPrimeGraph`:
  the containment $A(\Gamma_N(G)) \subseteq A(\Gamma_N(V(\mathbb{Z}G)))$.
- `Papers.arxiv_2607_29105.exact_arc_formula` (**Theorem 1.1**, `eq:identity`):
  $A(\Gamma_N(V(\mathbb{Z}G))) =
    A(\Gamma_N(G)) \cup \mathrm{Sym}(E(\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))))$.
- `Papers.arxiv_2607_29105.nPrimeGraphQuestion_iff_primeGraphQuestion` (**Theorem 1.1**,
  `eq:equivalence`):
  $\Gamma_N(V(\mathbb{Z}G)) = \Gamma_N(G) \iff
    \Gamma_{\mathrm{GK}}(V(\mathbb{Z}G)) = \Gamma_{\mathrm{GK}}(G)$.
- `Papers.arxiv_2607_29105.exists_order_mul_of_arc_notMem`,
  `Papers.arxiv_2607_29105.not_nPrimeGraphQuestion_iff_not_primeGraphQuestion` (**Corollary 1.2**,
  `cor:counterexample`): every arc $q \to p$ in $\Gamma_N(V(\mathbb{Z}G)) \setminus \Gamma_N(G)$
  yields a normalized unit of order $pq$, and counterexamples to NPQ and PQ coincide.
- `Papers.arxiv_2607_29105.commGroup_nPrimeGraphQuestion`,
  `Papers.arxiv_2607_29105.multiplicative_zmod_six_witness`,
  `Papers.arxiv_2607_29105.perm_fin_three_witness`:
  affirmative verification for all finite abelian groups and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2607_29105

/-! ### 1. Group embedding into `V(ℤG)` and forward inclusions -/

/-- Canonical group homomorphism embedding `G` into the normalized unit group `V(ℤG)`. -/
noncomputable def normalizedUnitsOfHom (G : Type*) [Group G] :
    G →* MonoidAlgebra.normalizedUnits ℤ G where
  toFun g := ⟨(MonoidAlgebra.of ℤ G).toHomUnits g, MonoidAlgebra.of_mem_normalizedUnits g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

/-- Definitional expansion of `normalizedUnitsOfHom`. -/
theorem normalizedUnitsOfHom_def (G : Type*) [Group G] :
    normalizedUnitsOfHom G =
      { toFun := fun g ↦
          ⟨(MonoidAlgebra.of ℤ G).toHomUnits g, MonoidAlgebra.of_mem_normalizedUnits g⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun g h ↦ Subtype.ext (map_mul _ g h) } := by
  rfl

/-- Application of `normalizedUnitsOfHom G` to an element `g : G`. -/
@[simp]
theorem coe_normalizedUnitsOfHom_apply {G : Type*} [Group G] (g : G) :
    ((normalizedUnitsOfHom G g : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
      MonoidAlgebra.single g (1 : ℤ) := by
  rfl

/-- The canonical homomorphism `normalizedUnitsOfHom G : G →* V(ℤG)` is injective. -/
theorem normalizedUnitsOfHom_injective (G : Type*) [Group G] :
    Function.Injective (normalizedUnitsOfHom G) := by
  intro g h hgh
  have hcoeff := congrArg
    (fun u : MonoidAlgebra.normalizedUnits ℤ G ↦
      ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G).coeff g) hgh
  rw [coe_normalizedUnitsOfHom_apply, coe_normalizedUnitsOfHom_apply] at hcoeff
  change (MonoidAlgebra.single g (1 : ℤ)).coeff g =
    (MonoidAlgebra.single h (1 : ℤ)).coeff g at hcoeff
  by_contra hne
  have hs : (MonoidAlgebra.single g (1 : ℤ)).coeff g = 1 := Finsupp.single_eq_same
  have hns : (MonoidAlgebra.single h (1 : ℤ)).coeff g = 0 :=
    Finsupp.single_eq_of_ne hne
  rw [hs, hns] at hcoeff
  exact one_ne_zero hcoeff

/-- The embedding $G \le V(\mathbb{Z}G)$ transfers every $N$-prime arc of `G` into
$\Gamma_N(V(\mathbb{Z}G))$. -/
theorem arcSet_nPrimeGraph_subset_normalizedUnitsNPrimeGraph (G : Type*) [Group G] [Finite G] :
    (Group.nPrimeGraph G).arcSet ⊆ (normalizedUnitsNPrimeGraph G).arcSet := by
  rintro ⟨q, p⟩ hqp
  rw [Digraph.mem_arcSet_iff] at hqp
  have hadj :=
    Group.nPrimeGraph_adj_of_injective (normalizedUnitsOfHom G)
      (normalizedUnitsOfHom_injective G) hqp
  have hsymm_q :
      (primeSpectrumEquiv G).symm q =
        ⟨(q : ℕ), Monoid.primeSpectrum_subset_of_injective
          (normalizedUnitsOfHom G) (normalizedUnitsOfHom_injective G) q.2⟩ :=
    Subtype.ext (coe_primeSpectrumEquiv_symm_apply G q)
  have hsymm_p :
      (primeSpectrumEquiv G).symm p =
        ⟨(p : ℕ), Monoid.primeSpectrum_subset_of_injective
          (normalizedUnitsOfHom G) (normalizedUnitsOfHom_injective G) p.2⟩ :=
    Subtype.ext (coe_primeSpectrumEquiv_symm_apply G p)
  rw [mem_arcSet_normalizedUnitsNPrimeGraph_iff, hsymm_q, hsymm_p]
  exact hadj

/-- The embedding $G \le V(\mathbb{Z}G)$ preserves edges of the Gruenberg--Kegel prime graph. -/
theorem edgeSet_primeGraph_subset_normalizedUnitsPrimeGraph (G : Type*) [Group G] [Finite G] :
    (Monoid.primeGraph G).edgeSet ⊆ (normalizedUnitsPrimeGraph G).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet, Monoid.primeGraph_adj_iff] at he
    rw [SimpleGraph.mem_edgeSet, normalizedUnitsPrimeGraph_adj_iff, Monoid.primeGraph_adj_iff,
      coe_primeSpectrumEquiv_symm_apply, coe_primeSpectrumEquiv_symm_apply]
    refine ⟨he.1, Monoid.orderSpectrum_subset_of_injective
      (normalizedUnitsOfHom G) (normalizedUnitsOfHom_injective G) he.2⟩

/-- Every symmetric pair coming from an edge of $\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))$ is an arc
of $\Gamma_N(V(\mathbb{Z}G))$. -/
theorem symEdgeSet_normalizedUnitsPrimeGraph_subset_arcSet (G : Type*) [Group G] [Finite G] :
    symEdgeSet (normalizedUnitsPrimeGraph G).edgeSet ⊆ (normalizedUnitsNPrimeGraph G).arcSet := by
  rintro ⟨q, p⟩ hqp
  rw [mem_symEdgeSet_pair_iff, double_arrow_normalizedUnits] at hqp
  exact hqp.2

/-! ### 2. Dichotomy for arcs of `Γ_N(V(ℤG))` and Theorem 1.1 (`thm:main`) -/

private lemma conj_pow_eq_zpow_pow_main {G : Type*} [Group G] {u v : G} {r : ℤ}
    (hconj : v⁻¹ * u * v = u ^ r) (k : ℕ) :
    (v ^ k)⁻¹ * u * (v ^ k) = u ^ (r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (v ^ (k + 1))⁻¹ * u * (v ^ (k + 1))
          = v⁻¹ * ((v ^ k)⁻¹ * u * (v ^ k)) * v := by
              rw [pow_succ, mul_inv_rev]
              group
      _ = v⁻¹ * (u ^ (r ^ k)) * v := by rw [ih]
      _ = (v⁻¹ * u * v) ^ (r ^ k) := by
          simpa using (conj_zpow (a := v⁻¹) (b := u) (i := r ^ k)).symm
      _ = (u ^ r) ^ (r ^ k) := by rw [hconj]
      _ = u ^ (r * r ^ k) := (zpow_mul u r (r ^ k)).symm
      _ = u ^ (r ^ (k + 1)) := by rw [pow_succ']

/-- Converse dichotomy in Section 4: any arc `(q, p)` of $\Gamma_N(V(\mathbb{Z}G))$ either
belongs to $\Gamma_N(G)$ or corresponds to an undirected edge `{q, p}` of
$\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))$. -/
theorem mem_arcSet_normalizedUnitsNPrimeGraph_imp {G : Type*} [Group G] [Finite G]
    {q p : Monoid.primeSpectrum G}
    (hqp : (q, p) ∈ (normalizedUnitsNPrimeGraph G).arcSet) :
    (q, p) ∈ (Group.nPrimeGraph G).arcSet ∨
      (q, p) ∈ symEdgeSet (normalizedUnitsPrimeGraph G).edgeSet := by
  rw [mem_arcSet_normalizedUnitsNPrimeGraph_iff] at hqp
  have hne : (q : ℕ) ≠ (p : ℕ) := by
    have hne' := (Group.nPrimeGraph_adj_iff.mp hqp).1
    simpa [coe_primeSpectrumEquiv_symm_apply] using hne'
  obtain ⟨u, v, hu_ord, hv_ord, hv_norm⟩ := Group.exists_zpowers_of_nPrimeGraph_adj hqp
  rw [coe_primeSpectrumEquiv_symm_apply] at hu_ord hv_ord
  have hmem_zp : v⁻¹ * u * v ∈ Subgroup.zpowers u := by
    refine (Subgroup.mem_normalizer_iff.mp hv_norm (v⁻¹ * u * v)).mpr ?_
    have heq : v * (v⁻¹ * u * v) * v⁻¹ = u := by group
    rw [heq]
    exact Subgroup.mem_zpowers u
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hmem_zp
  have hconj : v⁻¹ * u * v = u ^ r := hr.symm
  by_cases hr1 : (r : ZMod (p : ℕ)) = 1
  · right
    have hmod : (1 : ℤ) ≡ r [ZMOD (p : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa using hr1.symm
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hr_eq : r = 1 + ((p : ℕ) : ℤ) * t := by linarith
    have hur : u ^ r = u := by
      rw [hr_eq, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← hu_ord, pow_orderOf_eq_one,
        one_zpow, mul_one]
    have hcomm : Commute u v := by
      have hconj1 : v⁻¹ * u * v = u := hconj.trans hur
      calc
        u * v = v * (v⁻¹ * u * v) := by group
        _ = v * u := by rw [hconj1]
    have hcop : Nat.Coprime (orderOf u) (orderOf v) := by
      rw [hu_ord, hv_ord]
      exact (Nat.coprime_primes p.2.2 q.2.2).mpr hne.symm
    have huv_ord : orderOf (u * v) = (q : ℕ) * (p : ℕ) := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hu_ord, hv_ord, mul_comm]
    have huv_fin : IsOfFinOrder (u * v) :=
      orderOf_pos_iff.mp (huv_ord.symm ▸ mul_pos q.2.2.pos p.2.2.pos)
    rw [mem_symEdgeSet_pair_iff, mem_edgeSet_normalizedUnitsPrimeGraph_iff]
    exact ⟨hne, Monoid.mem_orderSpectrum_iff.mpr ⟨u * v, huv_fin, huv_ord⟩⟩
  · left
    have hvq : v ^ (q : ℕ) = 1 := hv_ord ▸ pow_orderOf_eq_one v
    have hu_pow : u ^ (r ^ (q : ℕ)) = u := by
      rw [← conj_pow_eq_zpow_pow_main hconj (q : ℕ), hvq, inv_one, one_mul, mul_one]
    have hu_sub : u ^ (r ^ (q : ℕ) - 1) = 1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hu_pow, mul_inv_cancel]
    have hdvd_p : ((p : ℕ) : ℤ) ∣ r ^ (q : ℕ) - 1 := by
      rw [← hu_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hu_sub
    have hrq_zmod : (r : ZMod (p : ℕ)) ^ (q : ℕ) = 1 := by
      have hmod : (r ^ (q : ℕ) : ℤ) ≡ 1 [ZMOD ((p : ℕ) : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hdvd_p).symm
      rw [← ZMod.intCast_eq_intCast_iff] at hmod
      simpa using hmod
    have hdvd_q : orderOf (r : ZMod (p : ℕ)) ∣ (q : ℕ) :=
      orderOf_dvd_of_pow_eq_one hrq_zmod
    have hord_r : orderOf (r : ZMod (p : ℕ)) = (q : ℕ) := by
      rcases (Nat.dvd_prime q.2.2).mp hdvd_q with h1 | hq_eq
      · exact False.elim (hr1 (orderOf_eq_one_iff.mp h1))
      · exact hq_eq
    rw [Digraph.mem_arcSet_iff]
    exact transfer_nPrime_arc_of_spectrum hne.symm hu_ord hv_ord hconj hord_r

/-- **Theorem 1.1 (Exact arc formula)** (`thm:main`, `eq:identity`): for every finite group `G`,
\[
  A(\Gamma_N(V(\mathbb{Z}G)))
  = A(\Gamma_N(G)) \cup \mathrm{Sym}\bigl(E(\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G)))\bigr).
\] -/
theorem exact_arc_formula (G : Type*) [Group G] [Finite G] :
    (normalizedUnitsNPrimeGraph G).arcSet =
      (Group.nPrimeGraph G).arcSet ∪ symEdgeSet (normalizedUnitsPrimeGraph G).edgeSet := by
  ext ⟨q, p⟩
  constructor
  · intro hqp
    exact mem_arcSet_normalizedUnitsNPrimeGraph_imp hqp
  · rintro (hqp | hqp)
    · exact arcSet_nPrimeGraph_subset_normalizedUnitsNPrimeGraph G hqp
    · exact symEdgeSet_normalizedUnitsPrimeGraph_subset_arcSet G hqp

/-- **Theorem 1.1 (Equivalence of NPQ and PQ)** (`thm:main`, `eq:equivalence`): for every finite
group `G`, the $N$-Prime Graph Question holds for `G` if and only if the Prime Graph Question
holds for `G`. -/
theorem nPrimeGraphQuestion_iff_primeGraphQuestion (G : Type*) [Group G] [Finite G] :
    NPrimeGraphQuestion G ↔ PrimeGraphQuestion G := by
  constructor
  · intro hnpq
    rw [primeGraphQuestion_iff_edgeSet]
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [double_arrow_normalizedUnits, double_arrow_principle]
      simp only [Digraph.mem_arcSet_iff]
      have hadj := (nPrimeGraphQuestion_iff_adj G).mp hnpq
      rw [hadj q p, hadj p q]
  · intro hpq
    rw [nPrimeGraphQuestion_iff_arcSet, exact_arc_formula, Set.union_eq_left]
    have hedge : (normalizedUnitsPrimeGraph G).edgeSet = (Monoid.primeGraph G).edgeSet :=
      (primeGraphQuestion_iff_edgeSet G).mp hpq
    rw [hedge]
    rintro ⟨q, p⟩ hqp
    rw [mem_symEdgeSet_pair_iff, double_arrow_principle] at hqp
    exact hqp.2

/-- Universal equivalence between NPQ and PQ across all finite groups in any universe `u`. -/
theorem forall_nPrimeGraphQuestion_iff_forall_primeGraphQuestion.{u} :
    (∀ (G : Type u) [Group G] [Finite G], NPrimeGraphQuestion G) ↔
      (∀ (G : Type u) [Group G] [Finite G], PrimeGraphQuestion G) := by
  constructor
  · intro h G _ _
    exact (nPrimeGraphQuestion_iff_primeGraphQuestion G).mp (h G)
  · intro h G _ _
    exact (nPrimeGraphQuestion_iff_primeGraphQuestion G).mpr (h G)

/-! ### 3. Corollary 1.2 (`cor:counterexample`) and class transfer -/

/-- **Corollary 1.2** (`cor:counterexample`, first assertion): if an arc $q \to p$ occurs in
$\Gamma_N(V(\mathbb{Z}G))$ but not in $\Gamma_N(G)$, then $\{q, p\}$ is an edge of
$\Gamma_{\mathrm{GK}}(V(\mathbb{Z}G))$ and $V(\mathbb{Z}G)$ contains an element of order $pq$. -/
theorem exists_order_mul_of_arc_notMem {G : Type*} [Group G] [Finite G]
    {q p : Monoid.primeSpectrum G}
    (hV : (q, p) ∈ (normalizedUnitsNPrimeGraph G).arcSet)
    (hG : (q, p) ∉ (Group.nPrimeGraph G).arcSet) :
    s(q, p) ∈ (normalizedUnitsPrimeGraph G).edgeSet ∧
      ∃ u : MonoidAlgebra.normalizedUnits ℤ G, orderOf u = (p : ℕ) * (q : ℕ) := by
  rw [exact_arc_formula] at hV
  rcases hV with hmem | hsym
  · exact False.elim (hG hmem)
  · rw [mem_symEdgeSet_pair_iff] at hsym
    have hedge := hsym
    rw [mem_edgeSet_normalizedUnitsPrimeGraph_iff] at hsym
    obtain ⟨u, _, hu_ord⟩ := Monoid.mem_orderSpectrum_iff.mp hsym.2
    exact ⟨hedge, u, by rwa [mul_comm]⟩

/-- **Corollary 1.2** (`cor:counterexample`, second assertion): a finite group `G` is a
counterexample to the $N$-Prime Graph Question if and only if it is a counterexample to the Prime
Graph Question. -/
theorem not_nPrimeGraphQuestion_iff_not_primeGraphQuestion (G : Type*) [Group G] [Finite G] :
    ¬ NPrimeGraphQuestion G ↔ ¬ PrimeGraphQuestion G :=
  not_congr (nPrimeGraphQuestion_iff_primeGraphQuestion G)

/-- Affirmative class transfer (Section 1): any affirmative answer to the Prime Graph Question
for a finite group `G` automatically yields the $N$-Prime Graph Question for `G`. -/
theorem nPrimeGraphQuestion_of_primeGraphQuestion {G : Type*} [Group G] [Finite G]
    (h : PrimeGraphQuestion G) : NPrimeGraphQuestion G :=
  (nPrimeGraphQuestion_iff_primeGraphQuestion G).mpr h

/-! ### 4. Affirmative finite commutative groups and non-vacuity witnesses -/

/-- Every finite commutative group satisfies the Prime Graph Question (since $V(\mathbb{Z}G)$
is commutative, so both prime graphs are complete). -/
theorem commGroup_primeGraphQuestion (G : Type*) [CommGroup G] [Finite G] :
    PrimeGraphQuestion G := by
  rw [primeGraphQuestion_iff_adj]
  intro p q
  have hpG := CommGroup.primeGraph_eq_top G
  have hpV := CommGroup.primeGraph_eq_top (MonoidAlgebra.normalizedUnits ℤ G)
  simp only [normalizedUnitsPrimeGraph_adj_iff, hpV, hpG, SimpleGraph.top_adj, ne_eq,
    Subtype.ext_iff, coe_primeSpectrumEquiv_symm_apply]

/-- Every finite commutative group satisfies the $N$-Prime Graph Question by Theorem 1.1. -/
theorem commGroup_nPrimeGraphQuestion (G : Type*) [CommGroup G] [Finite G] :
    NPrimeGraphQuestion G :=
  nPrimeGraphQuestion_of_primeGraphQuestion (commGroup_primeGraphQuestion G)

/-- Non-vacuity witness on the cyclic group $\mathbb{Z}/6\mathbb{Z}$ (`Multiplicative (ZMod 6)`):
its prime spectrum is `{2, 3}`, both Prime Graph Question and $N$-Prime Graph Question hold, and
both arcs `2 → 3` and `3 → 2` occur in $\Gamma_N(V(\mathbb{Z}[\mathbb{Z}/6\mathbb{Z}]))$. -/
theorem multiplicative_zmod_six_witness :
    Monoid.primeSpectrum (Multiplicative (ZMod 6)) = {2, 3} ∧
      PrimeGraphQuestion (Multiplicative (ZMod 6)) ∧
      NPrimeGraphQuestion (Multiplicative (ZMod 6)) ∧
      (normalizedUnitsNPrimeGraph (Multiplicative (ZMod 6))).Adj
        ⟨2, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩
        ⟨3, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩ ∧
      (normalizedUnitsNPrimeGraph (Multiplicative (ZMod 6))).Adj
        ⟨3, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩
        ⟨2, by rw [primeSpectrum_multiplicative_zmod_six]; simp⟩ := by
  have hpq := commGroup_primeGraphQuestion (Multiplicative (ZMod 6))
  have hnpq := commGroup_nPrimeGraphQuestion (Multiplicative (ZMod 6))
  refine ⟨primeSpectrum_multiplicative_zmod_six, hpq, hnpq, ?_, ?_⟩
  · rw [(nPrimeGraphQuestion_iff_adj (Multiplicative (ZMod 6))).mp hnpq]
    exact Group.nPrimeGraph_multiplicative_zmod_six_adj_two_three
  · rw [(nPrimeGraphQuestion_iff_adj (Multiplicative (ZMod 6))).mp hnpq]
    exact Group.nPrimeGraph_multiplicative_zmod_six_adj_three_two

/-- Non-vacuity witness on the symmetric group $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`):
$\Gamma_N(\mathrm{Sym}(3))$ is strictly asymmetric (containing `2 → 3` without `3 → 2`), the
Gruenberg--Kegel graph of $\mathrm{Sym}(3)$ is empty (`⊥`), and the exact arc formula holds for
`V(ℤ[Sym(3)])`. -/
theorem perm_fin_three_witness :
    Monoid.primeSpectrum (Equiv.Perm (Fin 3)) = {2, 3} ∧
      Monoid.primeGraph (Equiv.Perm (Fin 3)) = ⊥ ∧
      ¬ (Group.nPrimeGraph (Equiv.Perm (Fin 3))).IsSymmetric ∧
      (normalizedUnitsNPrimeGraph (Equiv.Perm (Fin 3))).arcSet =
        (Group.nPrimeGraph (Equiv.Perm (Fin 3))).arcSet ∪
          symEdgeSet (normalizedUnitsPrimeGraph (Equiv.Perm (Fin 3))).edgeSet :=
  ⟨primeSpectrum_perm_fin_three, primeGraph_perm_fin_three_eq_bot,
    Group.not_isSymmetric_nPrimeGraph_perm_fin_three,
    exact_arc_formula (Equiv.Perm (Fin 3))⟩

end Papers.arxiv_2607_29105

end
