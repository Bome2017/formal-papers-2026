module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21274.LocalTestsAndBottom
public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Topology.DomainTopology.StrongDSpace

/-!
# Common Upper Bounds and Sobriety

This module formalizes Section 5 of `arXiv:2609.21274v1`, studying
sobriety of Scott spaces via upper-bound sections and the common-upper-bound relation in `P × P`,
constructing the countable algebraic (and pointed algebraic $L$-dcpo) non-strong-$d$-space example
of Lawson and Xu, and deriving conditional sobriety corollaries under local completeness hypotheses.

## Main declarations & source correspondence (`arXiv:2609.21274v1`)

- `\label{eq:upper-bound-sets}`, `\label{lem:upper-bound-sections}`: `upperBoundSection`,
  `commonUpperIn`, `upperBoundSections_iff_isClosed_commonUpperIn`.
- `\label{prop:irreducible-upper-bound-sober}`,
  `\label{eq:irreducible-upper-bound-condition}`: `quasiSober_iff_upperBoundSections_of_scott_sq`.
- `\label{cor:sequential-upper-bound}`, `\label{eq:sequential-upper-bound-lifting}`:
  `quasiSober_iff_sequential_upperBound_of_scott_sq`.
- `\label{ex:Ldcpo-not-strong}` and Figure 1: `LawsonXuPt` (with `Countable`, `PartialOrder`,
  `Order.IsDirectedComplete`, `Order.IsAlgebraicPreorder`, `Order.IsContinuousPreorder`,
  `Order.IsMeetContinuousDcpo`, `quasiSober_withScott_lawsonXuPt`,
  `not_isClosed_upperBoundSection_lawsonXuPt_b`, `not_isStrongDSpace_withScott_lawsonXuPt`) and
  `WithBot LawsonXuPt` (`isLDcpo_withBot_lawsonXuPt`, `isAlgebraicPreorder_withBot_lawsonXuPt`,
  `isMeetContinuous_withBot_lawsonXuPt`, `quasiSober_withScott_withBot_lawsonXuPt`,
  `not_isStrongDSpace_withScott_withBot_lawsonXuPt`).
- `\label{cor:conditional-sobriety}` (1)–(4): `conditional_sobriety_of_strongDSpace`,
  `conditional_sobriety_of_hasPropertyR`, `conditional_sobriety_of_wellFiltered_coherent`,
  `conditional_sobriety_of_upperSemicompact`.
- `\label{cor:finite-upper-bound-generators}`: `sober_of_finite_upperBound_generators`.

All declarations are proved unconditionally under standard Lean axioms. Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2609_21274

open Set Topology

/-! ### Upper-Bound Sections and the Common-Upper-Bound Relation -/

/-- For a subset `A` of a preorder `P` and `x : P`, the upper-bound section
`upperBoundSection A x` is `(lowerClosure (Set.Ici x ∩ A) : Set P)`, consisting of all elements
sharing an upper bound in `A` with `x`. -/
def upperBoundSection {P : Type*} [Preorder P] (A : Set P) (x : P) : Set P :=
  (lowerClosure (Ici x ∩ A) : Set P)

/-- Unfolding equation for `upperBoundSection`. -/
theorem upperBoundSection_def {P : Type*} [Preorder P] (A : Set P) (x : P) :
    upperBoundSection A x = (lowerClosure (Ici x ∩ A) : Set P) := by rfl

/-- Membership characterization for `upperBoundSection`. -/
@[simp, grind =]
theorem upperBoundSection_iff {P : Type*} [Preorder P] {A : Set P} {x y : P} :
    y ∈ upperBoundSection A x ↔ ∃ a ∈ A, x ≤ a ∧ y ≤ a := by
  rw [upperBoundSection_def, SetLike.mem_coe, mem_lowerClosure]
  exact ⟨fun ⟨a, ⟨hxa, haA⟩, hya⟩ ↦ ⟨a, haA, hxa, hya⟩,
    fun ⟨a, haA, hxa, hya⟩ ↦ ⟨a, ⟨hxa, haA⟩, hya⟩⟩

/-- For a subset `A` of a preorder `P`, `commonUpperIn A` is the set of pairs `(x, y) : P × P`
admitting a common upper bound in `A`. -/
def commonUpperIn {P : Type*} [Preorder P] (A : Set P) : Set (P × P) :=
  {p : P × P | ∃ a ∈ A, p.1 ≤ a ∧ p.2 ≤ a}

/-- Unfolding equation for `commonUpperIn`. -/
theorem commonUpperIn_def {P : Type*} [Preorder P] (A : Set P) :
    commonUpperIn A = {p : P × P | ∃ a ∈ A, p.1 ≤ a ∧ p.2 ≤ a} := by rfl

/-- Membership characterization for `commonUpperIn`. -/
@[simp, grind =]
theorem commonUpperIn_iff {P : Type*} [Preorder P] {A : Set P} {p : P × P} :
    p ∈ commonUpperIn A ↔ ∃ a ∈ A, p.1 ≤ a ∧ p.2 ≤ a := by rw [commonUpperIn_def]; rfl

/-- An element `y` belongs to `upperBoundSection A x` if and only if `(x, y)` belongs to
`commonUpperIn A`. -/
theorem mem_upperBoundSection_iff_mem_commonUpperIn {P : Type*} [Preorder P] {A : Set P}
    {x y : P} : y ∈ upperBoundSection A x ↔ (x, y) ∈ commonUpperIn A := by simp

/-- Every upper-bound section `upperBoundSection A x` is a lower set. -/
theorem isLowerSet_upperBoundSection {P : Type*} [Preorder P] (A : Set P) (x : P) :
    IsLowerSet (upperBoundSection A x) := by
  rw [upperBoundSection_def]; exact (lowerClosure (Ici x ∩ A)).lower

/-- The common-upper-bound relation `commonUpperIn A` is a lower set in `P × P`. -/
theorem isLowerSet_commonUpperIn {P : Type*} [Preorder P] (A : Set P) :
    IsLowerSet (commonUpperIn A) :=
  fun _ _ hpq ⟨a, haA, hp1, hp2⟩ ↦ ⟨a, haA, hpq.1.trans hp1, hpq.2.trans hp2⟩

/-- The common-upper-bound relation `commonUpperIn A` is symmetric. -/
theorem commonUpperIn_symm {P : Type*} [Preorder P] {A : Set P} {x y : P} :
    (x, y) ∈ commonUpperIn A ↔ (y, x) ∈ commonUpperIn A := by
  simp only [commonUpperIn_iff]
  exact ⟨fun ⟨a, ha, hx, hy⟩ ↦ ⟨a, ha, hy, hx⟩, fun ⟨a, ha, hy, hx⟩ ↦ ⟨a, ha, hx, hy⟩⟩

/-- All upper-bound sections `upperBoundSection A x` are Scott-closed in `P` if and only if
`commonUpperIn A` is Scott-closed in `P × P` (valid for any subset `A` of a preorder `P`, and in
particular for Scott-closed subsets of a dcpo). -/
theorem upperBoundSections_iff_isClosed_commonUpperIn {P : Type*} [Preorder P] {A : Set P} :
    (∀ x : P, IsClosed[scott P univ] (upperBoundSection A x)) ↔
      IsClosed[scott (P × P) univ] (commonUpperIn A) := by
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  let _ : TopologicalSpace (P × P) := scott (P × P) univ
  have _ : IsScott (P × P) univ := ⟨rfl⟩
  constructor
  · intro hsec
    rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨isLowerSet_commonUpperIn A, fun D hDE hDne hDdir ⟨p, q⟩ hDlub ↦ ?_⟩
    have hv_in : ∀ w ∈ D, w.2 ∈ upperBoundSection A p := by
      rintro ⟨u, v⟩ huv
      let T : Set (P × P) := {w ∈ D | u ≤ w.1 ∧ v ≤ w.2}
      have hTsub : T ⊆ D := fun _ hw ↦ hw.1
      have hTne : T.Nonempty := ⟨(u, v), huv, le_rfl, le_rfl⟩
      have hTdir : DirectedOn (· ≤ ·) T := fun w₁ hw₁ w₂ hw₂ ↦ by
        obtain ⟨z, hzD, h1z, h2z⟩ := hDdir w₁ hw₁.1 w₂ hw₂.1
        exact ⟨z, ⟨hzD, hw₁.2.1.trans h1z.1, hw₁.2.2.trans h1z.2⟩, h1z, h2z⟩
      have hTcof : ∀ w ∈ D, ∃ z ∈ T, w ≤ z := fun w hw ↦ by
        obtain ⟨z, hzD, hwz, huvz⟩ := hDdir w hw (u, v) huv
        exact ⟨z, ⟨hzD, huvz.1, huvz.2⟩, hwz⟩
      have hTlub : IsLUB T (p, q) := (isLUB_iff_of_cofinal hTsub hTcof (p, q)).mpr hDlub
      have hfst_lub : IsLUB (Prod.fst '' T) p := by
        refine ⟨by rintro _ ⟨w, hwT, rfl⟩; exact (hTlub.1 hwT).1, fun b hb ↦ ?_⟩
        have hbq : (b, q) ∈ upperBounds T := fun w hwT ↦ ⟨hb ⟨w, hwT, rfl⟩, (hTlub.1 hwT).2⟩
        exact (hTlub.2 hbq).1
      have hfst_sub : Prod.fst '' T ⊆ upperBoundSection A v := by
        rintro _ ⟨w, ⟨hwD, _, hvw⟩, rfl⟩
        obtain ⟨a, haA, hw1a, hw2a⟩ := commonUpperIn_iff.mp (hDE hwD)
        exact upperBoundSection_iff.mpr ⟨a, haA, hvw.trans hw2a, hw1a⟩
      have hp_mem : p ∈ upperBoundSection A v :=
        (IsScott.dirSupClosed_of_isClosed (hsec v)) hfst_sub (hTne.image _)
          (directedOn_image.mpr (hTdir.mono fun _ _ h ↦ h.1)) hfst_lub
      exact mem_upperBoundSection_iff_mem_commonUpperIn.mpr
        (commonUpperIn_symm.mp (mem_upperBoundSection_iff_mem_commonUpperIn.mp hp_mem))
    have hsnd_lub : IsLUB (Prod.snd '' D) q := by
      refine ⟨by rintro _ ⟨w, hwD, rfl⟩; exact (hDlub.1 hwD).2, fun b hb ↦ ?_⟩
      have hpb : (p, b) ∈ upperBounds D := fun w hwD ↦ ⟨(hDlub.1 hwD).1, hb ⟨w, hwD, rfl⟩⟩
      exact (hDlub.2 hpb).2
    have hsnd_sub : Prod.snd '' D ⊆ upperBoundSection A p := by
      rintro _ ⟨w, hwD, rfl⟩; exact hv_in w hwD
    have hq_mem : q ∈ upperBoundSection A p :=
      (IsScott.dirSupClosed_of_isClosed (hsec p)) hsnd_sub (hDne.image _)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.2)) hsnd_lub
    exact mem_upperBoundSection_iff_mem_commonUpperIn.mp hq_mem
  · intro hE x
    let f : P → P × P := fun y ↦ (x, y)
    have hf_scott : ScottContinuous f := fun D hDne _ u hu ↦ by
      refine ⟨by rintro _ ⟨y, hyD, rfl⟩; exact ⟨le_rfl, hu.1 hyD⟩, fun ⟨b₁, b₂⟩ hb ↦ ?_⟩
      obtain ⟨y₀, hy₀⟩ := hDne
      exact ⟨(hb ⟨y₀, hy₀, rfl⟩).1, hu.2 fun y hyD ↦ (hb ⟨y, hyD, rfl⟩).2⟩
    have hf_cont : Continuous f :=
      (IsScott.scottContinuousOn_iff_continuous (D := univ)
        (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr hf_scott)
    have hpre : f ⁻¹' commonUpperIn A = upperBoundSection A x := by ext y; simp [f]
    rw [← hpre]
    exact hE.preimage hf_cont

/-! ### Sobriety Equivalences Under the Binary Scott-Product Hypothesis -/

/-- For a dcpo `P` whose square satisfies `scott (P × P) univ = scott P univ × scott P univ`,
the Scott space `WithScott P` is sober if and only if `upperBoundSection (toScott ⁻¹' A) x` is
Scott-closed for every irreducible closed subset `A` of `WithScott P` and every `x : P`. -/
theorem quasiSober_iff_upperBoundSections_of_scott_sq {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P]
    (hsq : scott (P × P) univ = @instTopologicalSpaceProd P P (scott P univ) (scott P univ)) :
    QuasiSober (WithScott P) ↔
      ∀ (A : Set (WithScott P)), IsIrreducible A → IsClosed A →
        ∀ x : P, IsClosed[scott P univ] (upperBoundSection (WithScott.toScott ⁻¹' A) x) := by
  constructor
  · intro hSober A hAirr hAcl x
    obtain ⟨s, hs⟩ := hSober.sober hAirr hAcl
    let a : P := WithScott.ofScott s
    have hA_eq : WithScott.toScott ⁻¹' A = Iic a := by rw [← hs, IsScott.closure_singleton]; rfl
    rw [hA_eq]
    by_cases hxa : x ≤ a
    · have hsec : upperBoundSection (Iic a) x = Iic a := by
        ext y; simp only [upperBoundSection_iff, mem_Iic]
        exact ⟨fun ⟨b, hba, _, hyb⟩ ↦ hyb.trans hba, fun hya ↦ ⟨a, le_rfl, hxa, hya⟩⟩
      rw [hsec]
      exact @isClosed_Iic (WithScott P) _ _ _ (WithScott.toScott a)
    · have hsec : upperBoundSection (Iic a) x = ∅ := by
        ext y; simp only [upperBoundSection_iff, mem_Iic, mem_empty_iff_false, iff_false,
          not_exists, not_and]
        exact fun b hba hxb _ ↦ hxa (hxb.trans hba)
      rw [hsec]
      exact @isClosed_empty P (scott P univ)
  · intro hcond
    refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
    let A₀ : Set P := WithScott.toScott ⁻¹' A
    have hE_scott : IsClosed[scott (P × P) univ] (commonUpperIn A₀) :=
      upperBoundSections_iff_isClosed_commonUpperIn.mp (hcond A hAirr hAcl)
    have hE_prod :
        IsClosed[@instTopologicalSpaceProd P P (scott P univ) (scott P univ)]
          (commonUpperIn A₀) := by rwa [← hsq]
    let _ : TopologicalSpace P := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    let φ : WithScott P × WithScott P → P × P :=
      fun q ↦ (WithScott.ofScott q.1, WithScott.ofScott q.2)
    have hof_cont : Continuous (WithScott.ofScott : WithScott P → P) := continuous_id
    let E' : Set (WithScott P × WithScott P) := φ ⁻¹' commonUpperIn A₀
    have hE'cl : IsClosed E' := hE_prod.preimage (hof_cont.prodMap hof_cont)
    let Δ : Set (WithScott P × WithScott P) := (fun s ↦ (s, s)) '' A
    have hΔ_sub : Δ ⊆ E' := by
      rintro _ ⟨s, hsA, rfl⟩
      exact commonUpperIn_iff.mpr ⟨WithScott.ofScott s, hsA, le_rfl, le_rfl⟩
    have hAA_cl : A ×ˢ A ⊆ closure Δ := by
      rintro ⟨x, y⟩ ⟨hxA, hyA⟩
      refine mem_closure_iff.mpr fun W hW hxW ↦ ?_
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxW
      obtain ⟨z, hzA, hzU, hzV⟩ :=
        hAirr.isPreirreducible U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
      exact ⟨(z, z), hUV ⟨hzU, hzV⟩, z, hzA, rfl⟩
    have hAA_E : A ×ˢ A ⊆ E' := hAA_cl.trans (closure_minimal hΔ_sub hE'cl)
    have hA₀ne : A₀.Nonempty := ⟨WithScott.ofScott hAirr.nonempty.some, hAirr.nonempty.some_mem⟩
    have hA₀dir : DirectedOn (· ≤ ·) A₀ := fun x hxA₀ y hyA₀ ↦ by
      have hxy : (WithScott.toScott x, WithScott.toScott y) ∈ E' := hAA_E ⟨hxA₀, hyA₀⟩
      exact commonUpperIn_iff.mp hxy
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hA₀ne hA₀dir
    have hA₀cl : IsClosed[scott P univ] A₀ := hAcl
    have huA₀ : u ∈ A₀ := (IsScott.dirSupClosed_of_isClosed hA₀cl) Subset.rfl hA₀ne hA₀dir hu
    have hA₀low : IsLowerSet A₀ := IsScott.isLowerSet_of_isClosed hA₀cl
    refine ⟨WithScott.toScott u, ?_⟩
    change closure {WithScott.toScott u} = A
    rw [IsScott.closure_singleton]
    ext s; exact ⟨fun hsu ↦ hA₀low hsu huA₀, fun hsA ↦ hu.1 hsA⟩

/-- Sequential common-upper-bound sobriety criterion for countable dcpos satisfying the binary
Scott-product equality. -/
theorem quasiSober_iff_sequential_upperBound_of_scott_sq {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Countable P]
    (hsq : scott (P × P) univ = @instTopologicalSpaceProd P P (scott P univ) (scott P univ)) :
    QuasiSober (WithScott P) ↔
      ∀ (A : Set (WithScott P)), IsIrreducible A → IsClosed A →
        ∀ (x : P), WithScott.toScott x ∈ A →
          ∀ (y : ℕ → P), Monotone y → ∀ (u : P), IsLUB (range y) u →
            (∀ n : ℕ, ∃ a : P, WithScott.toScott a ∈ A ∧ x ≤ a ∧ y n ≤ a) →
            ∃ a : P, WithScott.toScott a ∈ A ∧ x ≤ a ∧ u ≤ a := by
  rw [quasiSober_iff_upperBoundSections_of_scott_sq hsq]
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  constructor
  · intro hsec A hAirr hAcl x _ y hy u hylub hn
    have hsub : range y ⊆ upperBoundSection (WithScott.toScott ⁻¹' A) x := by
      rintro _ ⟨n, rfl⟩; exact upperBoundSection_iff.mpr (hn n)
    have hdir : DirectedOn (· ≤ ·) (range y) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨y (max i j), mem_range_self _, hy (le_max_left i j), hy (le_max_right i j)⟩
    exact upperBoundSection_iff.mp ((IsScott.dirSupClosed_of_isClosed (hsec A hAirr hAcl x))
      hsub (range_nonempty y) hdir hylub)
  · intro hseq A hAirr hAcl x
    let A₀ : Set P := WithScott.toScott ⁻¹' A
    have hA₀cl : IsClosed[scott P univ] A₀ := hAcl
    have hA₀low : IsLowerSet A₀ := IsScott.isLowerSet_of_isClosed hA₀cl
    by_cases hxA : WithScott.toScott x ∈ A
    · rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
      refine ⟨isLowerSet_upperBoundSection A₀ x, fun D hDsub hDne hDdir u hDlub ↦ ?_⟩
      classical
      obtain ⟨C, hCD, hCne, hCcnt, hCchain, hCcof, _⟩ :=
        cofinal_chain_of_countable_directed hDne hDdir (to_countable D)
      have hClub : IsLUB C u := (isLUB_iff_of_cofinal hCD hCcof u).mpr hDlub
      have _ : Nonempty C := hCne.to_subtype
      have _ : Countable C := hCcnt.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat C
      let seq : ℕ → C := fun n ↦
        Nat.rec (enum 0) (fun k prev ↦ if prev.1 ≤ (enum (k + 1)).1 then enum (k + 1) else prev) n
      let y : ℕ → P := fun n ↦ (seq n).1
      have hy_mono : Monotone y := monotone_nat_of_le_succ fun n ↦ by
        change (seq n).1 ≤ (if (seq n).1 ≤ (enum (n + 1)).1 then enum (n + 1) else seq n).1
        split_ifs with hle <;> [exact hle; exact le_rfl]
      have hy_ge : ∀ n : ℕ, (enum n).1 ≤ y n := fun n ↦ by
        cases n with
        | zero => exact le_rfl
        | succ k =>
          change (enum (k + 1)).1 ≤
            (if (seq k).1 ≤ (enum (k + 1)).1 then enum (k + 1) else seq k).1
          split_ifs with hle
          · exact le_rfl
          · exact (hCchain.total (seq k).2 (enum (k + 1)).2).resolve_left hle
      have hy_sub : range y ⊆ C := by rintro _ ⟨n, rfl⟩; exact (seq n).2
      have hy_cof : ∀ c ∈ C, ∃ z ∈ range y, c ≤ z := fun c hc ↦ by
        obtain ⟨n, hn⟩ := henum ⟨c, hc⟩
        exact ⟨y n, mem_range_self n, (congrArg Subtype.val hn).symm.le.trans (hy_ge n)⟩
      have hy_lub : IsLUB (range y) u := (isLUB_iff_of_cofinal hy_sub hy_cof u).mpr hClub
      have hn : ∀ n : ℕ, ∃ a : P, WithScott.toScott a ∈ A ∧ x ≤ a ∧ y n ≤ a := fun n ↦
        upperBoundSection_iff.mp (hDsub (hCD (seq n).2))
      exact upperBoundSection_iff.mpr (hseq A hAirr hAcl x hxA y hy_mono u hy_lub hn)
    · have hempty : upperBoundSection A₀ x = ∅ := by
        ext y; simp only [upperBoundSection_iff, mem_empty_iff_false, iff_false, not_exists,
          not_and]
        exact fun a haA hxa _ ↦ hxA (hA₀low hxa haA)
      rw [hempty]
      exact @isClosed_empty P (scott P univ)

/-! ### The Lawson–Xu Countable Algebraic Non-Strong-$d$-Space Example -/

/-- Carrier of the countable continuous (and algebraic) dcpo of Lawson and Xu whose Scott space is
sober yet fails to be a strong $d$-space (and whose pointed lift `WithBot LawsonXuPt` is a
countable meet-continuous $L$-dcpo failing the strong $d$-space property). -/
inductive LawsonXuPt : Type
  /-- Ascending chain elements $a_n$ ($n \ge 1$). -/
  | a (n : ℕ+)
  /-- Side element $b$ below every $\omega_n$. -/
  | b
  /-- Limit $\omega_0 = \bigvee_{n \ge 1} a_n$ of the ascending chain. -/
  | omega0
  /-- Maximal upper bounds $\omega_n$ above $b$ and $a_m$ ($m \le n$). -/
  | omega (n : ℕ+)
  deriving DecidableEq

/-- `LawsonXuPt` is countable. -/
instance instCountableLawsonXuPt : Countable LawsonXuPt := by
  let enc : LawsonXuPt → ℕ+ ⊕ ℕ+ ⊕ Bool
    | .a n => Sum.inl n
    | .omega n => Sum.inr (Sum.inl n)
    | .b => Sum.inr (Sum.inr false)
    | .omega0 => Sum.inr (Sum.inr true)
  have henc : Function.Injective enc := fun x y h ↦ by cases x <;> cases y <;> simp_all [enc]
  exact henc.countable

/-- Partial order on `LawsonXuPt` generated by $a_1 < a_2 < \cdots < \omega_0$, $b < \omega_n$,
and $a_m < \omega_n$ for $m \le n$. -/
instance instPartialOrderLawsonXuPt : PartialOrder LawsonXuPt where
  le x y :=
    x = y ∨ (∃ m n, x = .a m ∧ y = .a n ∧ m ≤ n) ∨ (∃ m, x = .a m ∧ y = .omega0) ∨
      (∃ n, x = .b ∧ y = .omega n) ∨ (∃ m n, x = .a m ∧ y = .omega n ∧ m ≤ n)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨m, n, rfl, rfl, hmn⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, k, h1, rfl, hnk⟩ | ⟨_, _, rfl⟩ | ⟨_, h1, _⟩ |
        ⟨_, k, h1, rfl, hnk⟩
      · exact Or.inr (Or.inl ⟨m, n, rfl, rfl, hmn⟩)
      · cases h1; exact Or.inr (Or.inl ⟨m, k, rfl, rfl, hmn.trans hnk⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩))
      · cases h1
      · cases h1; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, k, rfl, rfl, hmn.trans hnk⟩)))
    · rcases hyz with rfl | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)) | cases h1
    · rcases hyz with rfl | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))) | cases h1
    · rcases hyz with rfl | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, n, rfl, rfl, hmn⟩))) | cases h1
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨m, n, rfl, rfl, _⟩
    · rfl
    · rcases hyx with h | ⟨_, _, h1, h2, hnm⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h2, _⟩ <;>
        first | exact h.symm | (cases h1; cases h2; exact congrArg _ (le_antisymm hmn hnm)) |
          cases h1 | cases h2
    · rcases hyx with h | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact h.symm | cases h1
    · rcases hyx with h | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact h.symm | cases h1
    · rcases hyx with h | ⟨_, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩ <;>
        first | exact h.symm | cases h1

/-- Explicit disjunctive characterization of the order on `LawsonXuPt`. -/
theorem LawsonXuPt.le_iff {x y : LawsonXuPt} :
    x ≤ y ↔
      x = y ∨ (∃ m n, x = .a m ∧ y = .a n ∧ m ≤ n) ∨ (∃ m, x = .a m ∧ y = .omega0) ∨
        (∃ n, x = .b ∧ y = .omega n) ∨ (∃ m n, x = .a m ∧ y = .omega n ∧ m ≤ n) := by rfl

@[simp] private lemma lawsonXuPt_a_le_a {m n : ℕ+} :
    (LawsonXuPt.a m ≤ LawsonXuPt.a n) ↔ m ≤ n := by
  rw [LawsonXuPt.le_iff]
  simp only [LawsonXuPt.a.injEq, reduceCtorEq, false_and, exists_false, and_false, or_false]
  exact ⟨fun h ↦ h.elim le_of_eq fun ⟨_, _, hm, hn, hle⟩ ↦ hm ▸ hn ▸ hle,
    fun h ↦ Or.inr ⟨m, n, rfl, rfl, h⟩⟩

@[simp] private lemma lawsonXuPt_a_le_omega0 (m : ℕ+) : LawsonXuPt.a m ≤ .omega0 :=
  LawsonXuPt.le_iff.mpr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))

@[simp] private lemma lawsonXuPt_a_le_omega {m n : ℕ+} :
    (LawsonXuPt.a m ≤ LawsonXuPt.omega n) ↔ m ≤ n := by
  rw [LawsonXuPt.le_iff]
  simp only [reduceCtorEq, false_and, and_false, exists_false, LawsonXuPt.a.injEq,
    LawsonXuPt.omega.injEq, false_or]
  exact ⟨fun ⟨_, _, hm, hn, hle⟩ ↦ hm ▸ hn ▸ hle, fun h ↦ ⟨m, n, rfl, rfl, h⟩⟩

private lemma lawsonXuPt_not_a_le_b (m : ℕ+) : ¬ (LawsonXuPt.a m ≤ .b) := by
  rw [LawsonXuPt.le_iff]; simp

private lemma lawsonXuPt_b_le_omega (n : ℕ+) : LawsonXuPt.b ≤ .omega n :=
  LawsonXuPt.le_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))

@[simp] private lemma lawsonXuPt_b_le_iff {z : LawsonXuPt} :
    LawsonXuPt.b ≤ z ↔ z = .b ∨ ∃ n, z = .omega n := by rw [LawsonXuPt.le_iff]; cases z <;> simp

@[simp] private lemma lawsonXuPt_omega0_le_iff {z : LawsonXuPt} :
    LawsonXuPt.omega0 ≤ z ↔ z = .omega0 := by rw [LawsonXuPt.le_iff]; cases z <;> simp

@[simp] private lemma lawsonXuPt_omega_le_iff {n : ℕ+} {z : LawsonXuPt} :
    LawsonXuPt.omega n ≤ z ↔ z = .omega n := by rw [LawsonXuPt.le_iff]; cases z <;> simp [eq_comm]

@[simp] private lemma lawsonXuPt_le_b_iff {z : LawsonXuPt} :
    z ≤ LawsonXuPt.b ↔ z = .b := by rw [LawsonXuPt.le_iff]; cases z <;> simp

private lemma lawsonXuPt_le_a_iff {n : ℕ+} {z : LawsonXuPt} :
    z ≤ LawsonXuPt.a n ↔ ∃ m ≤ n, z = .a m := by cases z <;> simp

private lemma lawsonXuPt_directed_range_a : DirectedOn (· ≤ ·) (range LawsonXuPt.a) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨.a (max i j), ⟨max i j, rfl⟩,
    lawsonXuPt_a_le_a.mpr (le_max_left i j), lawsonXuPt_a_le_a.mpr (le_max_right i j)⟩

private lemma lawsonXuPt_isLUB_range_a : IsLUB (range LawsonXuPt.a) LawsonXuPt.omega0 := by
  refine ⟨by rintro _ ⟨m, rfl⟩; exact lawsonXuPt_a_le_omega0 m, fun v hv ↦ ?_⟩
  cases v with
  | a n =>
    exact absurd (lawsonXuPt_a_le_a.mp (hv ⟨n + 1, rfl⟩)) (not_le_of_gt (PNat.lt_add_right n 1))
  | b => exact absurd (hv ⟨1, rfl⟩) (lawsonXuPt_not_a_le_b 1)
  | omega0 => exact le_rfl
  | omega n =>
    exact absurd (lawsonXuPt_a_le_omega.mp (hv ⟨n + 1, rfl⟩))
      (not_le_of_gt (PNat.lt_add_right n 1))

private lemma lawsonXuPt_directed_cases {D : Set LawsonXuPt} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) :
    (∃ u ∈ D, ∀ d ∈ D, d ≤ u) ∨
      ((∀ d ∈ D, ∃ m : ℕ+, d = .a m) ∧
        (∀ n : ℕ+, ∃ m : ℕ+, n ≤ m ∧ .a m ∈ D) ∧
        IsLUB D .omega0) := by
  classical
  by_cases hmax : ∃ u ∈ D, ∀ d ∈ D, d ≤ u
  · exact Or.inl hmax
  · refine Or.inr ?_
    have hno_w0 : LawsonXuPt.omega0 ∉ D := fun hw0 ↦ hmax ⟨.omega0, hw0, fun d hd ↦ by
      obtain ⟨z, _, hwz, hdz⟩ := hDdir .omega0 hw0 d hd
      rwa [lawsonXuPt_omega0_le_iff.mp hwz] at hdz⟩
    have hno_wn : ∀ n : ℕ+, LawsonXuPt.omega n ∉ D := fun n hwn ↦
      hmax ⟨.omega n, hwn, fun d hd ↦ by
        obtain ⟨z, _, hwz, hdz⟩ := hDdir (.omega n) hwn d hd
        rwa [lawsonXuPt_omega_le_iff.mp hwz] at hdz⟩
    have hno_b : LawsonXuPt.b ∉ D := fun hb ↦ by
      have hex : ∃ d ∈ D, ¬ d ≤ .b := by by_contra! hall; exact hmax ⟨.b, hb, hall⟩
      obtain ⟨d, hdD, hdnb⟩ := hex
      obtain ⟨z, hzD, hbz, hdz⟩ := hDdir .b hb d hdD
      rcases lawsonXuPt_b_le_iff.mp hbz with rfl | ⟨n, rfl⟩
      · exact hdnb hdz
      · exact hno_wn n hzD
    have hall_a : ∀ d ∈ D, ∃ m : ℕ+, d = .a m := fun d hd ↦ by
      cases d with
      | a m => exact ⟨m, rfl⟩
      | b => exact absurd hd hno_b
      | omega0 => exact absurd hd hno_w0
      | omega n => exact absurd hd (hno_wn n)
    have hunbdd : ∀ n : ℕ+, ∃ m : ℕ+, n ≤ m ∧ .a m ∈ D := by
      intro n
      by_contra! hlt
      have hbnd : ∀ m : ℕ+, .a m ∈ D → (m : ℕ) ≤ n :=
        fun m hmD ↦ (not_le.mp fun hnm ↦ hlt m hnm hmD).le
      let k := Nat.findGreatest (fun k : ℕ ↦ ∃ hk : 0 < k, LawsonXuPt.a ⟨k, hk⟩ ∈ D) n
      obtain ⟨d₀, hd₀D⟩ := hDne
      obtain ⟨m₀, rfl⟩ := hall_a d₀ hd₀D
      obtain ⟨hk_pos, hkD⟩ :=
        Nat.findGreatest_spec (P := fun k : ℕ ↦ ∃ hk : 0 < k, LawsonXuPt.a ⟨k, hk⟩ ∈ D)
          (hbnd m₀ hd₀D) ⟨m₀.2, hd₀D⟩
      refine hmax ⟨.a ⟨k, hk_pos⟩, hkD, fun d hd ↦ ?_⟩
      obtain ⟨m, rfl⟩ := hall_a d hd
      exact lawsonXuPt_a_le_a.mpr (Nat.le_findGreatest (hbnd m hd) ⟨m.2, hd⟩)
    refine ⟨hall_a, hunbdd, ⟨fun d hd ↦ ?_, fun v hv ↦ lawsonXuPt_isLUB_range_a.2 ?_⟩⟩
    · obtain ⟨m, rfl⟩ := hall_a d hd; exact lawsonXuPt_a_le_omega0 m
    · rintro _ ⟨n, rfl⟩
      obtain ⟨m, hnm, hmD⟩ := hunbdd n
      exact (lawsonXuPt_a_le_a.mpr hnm).trans (hv hmD)

/-- `LawsonXuPt` is a directed-complete partial order. -/
instance instIsDirectedCompleteLawsonXuPt : Order.IsDirectedComplete LawsonXuPt where
  exists_isLUB {D} hDne hDdir := by
    rcases lawsonXuPt_directed_cases hDne hDdir with ⟨u, huD, hub⟩ | ⟨_, _, hlub⟩
    · exact ⟨u, hub, fun _ hb ↦ hb huD⟩
    · exact ⟨.omega0, hlub⟩

private lemma lawsonXuPt_wayBelow_self_of_ne_omega0 {x : LawsonXuPt} (hx : x ≠ .omega0) :
    Order.WayBelow x x := by
  rw [Order.wayBelow_iff]
  intro D u hDne hDdir hDlub hxu
  rcases lawsonXuPt_directed_cases hDne hDdir with ⟨w, hwD, hwb⟩ | ⟨_, hunbdd, hlub⟩
  · exact ⟨w, hwD, (hDlub.unique ⟨hwb, fun _ hb ↦ hb hwD⟩) ▸ hxu⟩
  · rw [hDlub.unique hlub] at hxu
    cases x with
    | a n =>
      obtain ⟨m, hnm, hmD⟩ := hunbdd n
      exact ⟨.a m, hmD, lawsonXuPt_a_le_a.mpr hnm⟩
    | b => simp at hxu
    | omega0 => exact absurd rfl hx
    | omega _ => simp at hxu

/-- Every chain element `.a n` is way-below `.omega0` in `LawsonXuPt`. -/
theorem LawsonXuPt.wayBelow_a_omega0 (n : ℕ+) : Order.WayBelow (.a n) (.omega0 : LawsonXuPt) :=
  (lawsonXuPt_wayBelow_self_of_ne_omega0 (by simp)).mono le_rfl (lawsonXuPt_a_le_omega0 n)

/-- `LawsonXuPt` is an algebraic dcpo (every point other than `.omega0` is compact, and `.omega0`
is the directed supremum of the compact chain elements `.a n`). -/
instance instIsAlgebraicPreorderLawsonXuPt : Order.IsAlgebraicPreorder LawsonXuPt := by
  rw [Order.isAlgebraicPreorder_iff_wayBelow_self]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x = .omega0
    · exact hx ▸ ⟨.a 1, lawsonXuPt_wayBelow_self_of_ne_omega0 (by simp),
        LawsonXuPt.wayBelow_a_omega0 1⟩
    · have hxx := lawsonXuPt_wayBelow_self_of_ne_omega0 hx
      exact ⟨x, hxx, hxx⟩
  · by_cases hx : x = .omega0
    · subst hx
      intro y hy z hz
      obtain ⟨_, ⟨m, rfl⟩, hym⟩ := Order.wayBelow_iff.mp hy.2 .omega0 (range_nonempty LawsonXuPt.a)
        lawsonXuPt_directed_range_a lawsonXuPt_isLUB_range_a le_rfl
      obtain ⟨_, ⟨n, rfl⟩, hzn⟩ := Order.wayBelow_iff.mp hz.2 .omega0 (range_nonempty LawsonXuPt.a)
        lawsonXuPt_directed_range_a lawsonXuPt_isLUB_range_a le_rfl
      exact ⟨.a (max m n),
        ⟨lawsonXuPt_wayBelow_self_of_ne_omega0 (by simp),
          LawsonXuPt.wayBelow_a_omega0 (max m n)⟩,
        hym.trans (lawsonXuPt_a_le_a.mpr (le_max_left m n)),
        hzn.trans (lawsonXuPt_a_le_a.mpr (le_max_right m n))⟩
    · exact fun y hy z hz ↦
        ⟨x, ⟨lawsonXuPt_wayBelow_self_of_ne_omega0 hx, lawsonXuPt_wayBelow_self_of_ne_omega0 hx⟩,
          hy.2.le_of_preorder, hz.2.le_of_preorder⟩
  · by_cases hx : x = .omega0
    · subst hx
      exact ⟨fun z hz ↦ hz.2.le_of_preorder, fun v hv ↦
        lawsonXuPt_isLUB_range_a.2 (by
          rintro _ ⟨n, rfl⟩
          exact hv ⟨lawsonXuPt_wayBelow_self_of_ne_omega0 (by simp),
            LawsonXuPt.wayBelow_a_omega0 n⟩)⟩
    · exact ⟨fun z hz ↦ hz.2.le_of_preorder, fun _ hv ↦
        hv ⟨lawsonXuPt_wayBelow_self_of_ne_omega0 hx, lawsonXuPt_wayBelow_self_of_ne_omega0 hx⟩⟩

/-- `LawsonXuPt` is a continuous dcpo. -/
instance instIsContinuousPreorderLawsonXuPt : Order.IsContinuousPreorder LawsonXuPt :=
  Order.IsAlgebraicPreorder.isContinuousPreorder

/-- `LawsonXuPt` is meet-continuous. -/
instance instIsMeetContinuousLawsonXuPt : Order.IsMeetContinuousDcpo LawsonXuPt :=
  Order.IsMeetContinuousDcpo.of_isContinuousPreorder

/-- The Scott space `WithScott LawsonXuPt` is sober. -/
theorem quasiSober_withScott_lawsonXuPt : QuasiSober (WithScott LawsonXuPt) :=
  inferInstance

/-- The upper-bound section `upperBoundSection univ LawsonXuPt.b` is not Scott-closed in
`LawsonXuPt`, since it contains every `LawsonXuPt.a n` without containing their supremum
`LawsonXuPt.omega0`. -/
theorem not_isClosed_upperBoundSection_lawsonXuPt_b :
    ¬ IsClosed[scott LawsonXuPt univ] (upperBoundSection univ LawsonXuPt.b) := by
  intro hcl
  let _ : TopologicalSpace LawsonXuPt := scott LawsonXuPt univ
  have _ : IsScott LawsonXuPt univ := ⟨rfl⟩
  have hsub : range LawsonXuPt.a ⊆ upperBoundSection univ LawsonXuPt.b := by
    rintro _ ⟨n, rfl⟩
    exact upperBoundSection_iff.mpr
      ⟨.omega n, trivial, lawsonXuPt_b_le_omega n, lawsonXuPt_a_le_omega.mpr le_rfl⟩
  have hw0 : LawsonXuPt.omega0 ∈ upperBoundSection univ LawsonXuPt.b :=
    (IsScott.dirSupClosed_of_isClosed hcl) hsub (range_nonempty LawsonXuPt.a)
      lawsonXuPt_directed_range_a lawsonXuPt_isLUB_range_a
  obtain ⟨w, _, hbw, hw0w⟩ := upperBoundSection_iff.mp hw0
  rw [lawsonXuPt_omega0_le_iff.mp hw0w] at hbw
  simp at hbw

private lemma not_isStrongDSpace_of_chain_obstruction {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {b u : P} {c : ℕ+ → P} (hc : Monotone c)
    (hlub : IsLUB (range c) u) (hub : ∀ n : ℕ+, ∃ w : P, b ≤ w ∧ c n ≤ w)
    (hdisj : ∀ z : P, u ≤ z → ¬ b ≤ z) :
    ¬ TopologicalSpace.IsStrongDSpace (WithScott P) := by
  intro hS
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  have hSP : TopologicalSpace.IsStrongDSpace P :=
    (Homeomorph.isStrongDSpace_iff (IsScott.withScottHomeomorph (α := P))).mp hS
  have hcl : IsClosed (lowerClosure (Ici b ∩ univ) : Set P) :=
    (Topology.IsScott.isStrongDSpace_iff_dirSupClosed.mp hSP) isClosed_univ b
  have hsub : range c ⊆ (lowerClosure (Ici b ∩ univ) : Set P) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨w, hbw, hcw⟩ := hub n
    exact ⟨w, ⟨hbw, trivial⟩, hcw⟩
  have hdir : DirectedOn (· ≤ ·) (range c) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨c (max i j), ⟨max i j, rfl⟩, hc (le_max_left i j), hc (le_max_right i j)⟩
  obtain ⟨z, ⟨hbz, _⟩, huz⟩ :=
    (IsScott.dirSupClosed_of_isClosed hcl) hsub (range_nonempty c) hdir hlub
  exact hdisj z huz hbz

/-- The Scott space `WithScott LawsonXuPt` is not a strong $d$-space. -/
theorem not_isStrongDSpace_withScott_lawsonXuPt :
    ¬ TopologicalSpace.IsStrongDSpace (WithScott LawsonXuPt) :=
  not_isStrongDSpace_of_chain_obstruction (b := .b) (u := .omega0) (c := .a)
    (fun _ _ h ↦ lawsonXuPt_a_le_a.mpr h) lawsonXuPt_isLUB_range_a
    (fun n ↦ ⟨.omega n, lawsonXuPt_b_le_omega n, lawsonXuPt_a_le_omega.mpr le_rfl⟩)
    fun z hwz hbz ↦ by rw [lawsonXuPt_omega0_le_iff.mp hwz] at hbz; simp at hbz

private lemma lawsonXuPt_nonempty_Iic_has_lub (r : LawsonXuPt) (S : Set (Iic r))
    (hSne : S.Nonempty) : ∃ u : Iic r, IsLUB S u := by
  have hchain : ∀ {q : LawsonXuPt} {T : Set (Iic q)}, T.Nonempty →
      (∀ x ∈ T, ∀ y ∈ T, x.1 ≤ y.1 ∨ y.1 ≤ x.1) → ∃ u : Iic q, IsLUB T u := by
    intro q T hTne htot
    let _ := isDirectedComplete_Iic q
    refine Order.IsDirectedComplete.exists_isLUB hTne fun x hx y hy ↦ ?_
    rcases htot x hx y hy with h | h
    · exact ⟨y, hy, Subtype.coe_le_coe.mp h, le_rfl⟩
    · exact ⟨x, hx, le_rfl, Subtype.coe_le_coe.mp h⟩
  cases r with
  | a n =>
    refine hchain hSne fun x _ y _ ↦ ?_
    obtain ⟨mx, _, hmx⟩ := lawsonXuPt_le_a_iff.mp x.2
    obtain ⟨my, _, hmy⟩ := lawsonXuPt_le_a_iff.mp y.2
    rw [hmx, hmy, lawsonXuPt_a_le_a, lawsonXuPt_a_le_a]; exact le_total mx my
  | b =>
    let bEl : Iic LawsonXuPt.b := ⟨.b, mem_Iic.mpr le_rfl⟩
    exact ⟨bEl, fun x _ ↦ x.2, fun _ hv ↦
      (Subtype.ext (lawsonXuPt_le_b_iff.mp hSne.some.2) : hSne.some = bEl) ▸ hv hSne.some_mem⟩
  | omega0 =>
    refine hchain hSne fun ⟨x, hxr⟩ _ ⟨y, hyr⟩ _ ↦ ?_
    cases x with
    | a mx =>
      cases y with
      | a my => simpa using le_total mx my
      | b => exact absurd (mem_Iic.mp hyr) (by simp)
      | omega0 => exact Or.inl (lawsonXuPt_a_le_omega0 mx)
      | omega _ => exact absurd (mem_Iic.mp hyr) (by simp)
    | b => exact absurd (mem_Iic.mp hxr) (by simp)
    | omega0 => exact Or.inr (mem_Iic.mp hyr)
    | omega _ => exact absurd (mem_Iic.mp hxr) (by simp)
  | omega n =>
    classical
    let topEl : Iic (LawsonXuPt.omega n) := ⟨.omega n, mem_Iic.mpr le_rfl⟩
    let bEl : Iic (LawsonXuPt.omega n) := ⟨.b, mem_Iic.mpr (lawsonXuPt_b_le_omega n)⟩
    by_cases htop : topEl ∈ S
    · exact ⟨topEl, fun x _ ↦ x.2, fun _ hv ↦ hv htop⟩
    · by_cases hb : bEl ∈ S
      · by_cases ha : ∃ x ∈ S, x ≠ bEl
        · obtain ⟨x, hxS, hxb⟩ := ha
          refine ⟨topEl, fun y _ ↦ y.2, fun v hv ↦ ?_⟩
          have hvx : x.1 ≤ v.1 := hv hxS
          rcases lawsonXuPt_b_le_iff.mp (hv hb : LawsonXuPt.b ≤ v.1) with hv_eq | ⟨m, hv_eq⟩
          · rw [hv_eq] at hvx; exact absurd (Subtype.ext (lawsonXuPt_le_b_iff.mp hvx)) hxb
          · have hvr : v.1 ≤ .omega n := v.2
            rw [hv_eq] at hvr
            have hveq : v = topEl :=
              Subtype.ext (hv_eq.trans (lawsonXuPt_omega_le_iff.mp hvr).symm)
            rw [hveq]
        · push Not at ha
          exact ⟨bEl, fun x hxS ↦ (ha x hxS).le, fun _ hv ↦ hv hb⟩
      · refine hchain hSne fun x hx y hy ↦ ?_
        have hall_a : ∀ z ∈ S, ∃ m : ℕ+, z.1 = .a m := fun ⟨z, hzr⟩ hz ↦ by
          cases z with
          | a m => exact ⟨m, rfl⟩
          | b => exact absurd hz hb
          | omega0 => exact absurd (mem_Iic.mp hzr) (by simp)
          | omega m =>
            cases (lawsonXuPt_omega_le_iff.mp hzr : LawsonXuPt.omega n = .omega m)
            exact absurd hz htop
        obtain ⟨mx, hmx⟩ := hall_a x hx
        obtain ⟨my, hmy⟩ := hall_a y hy
        rw [hmx, hmy, lawsonXuPt_a_le_a, lawsonXuPt_a_le_a]; exact le_total mx my

/-- `WithBot LawsonXuPt` is an $L$-dcpo. -/
theorem isLDcpo_withBot_lawsonXuPt : @Order.IsLDcpo (WithBot LawsonXuPt) _ :=
  isLDcpo_withBot_of_nonempty_Iic LawsonXuPt lawsonXuPt_nonempty_Iic_has_lub

/-- `WithBot LawsonXuPt` is an algebraic dcpo. -/
theorem isAlgebraicPreorder_withBot_lawsonXuPt :
    @Order.IsAlgebraicPreorder (WithBot LawsonXuPt) _ := by
  have hbot_wb : ∀ y : WithBot LawsonXuPt, Order.WayBelow ⊥ y := fun y ↦
    Order.wayBelow_iff.mpr fun _ _ hDne _ _ _ ↦ ⟨hDne.some, hDne.some_mem, bot_le⟩
  have hcoe_wb : ∀ {x : LawsonXuPt}, x ≠ .omega0 →
      Order.WayBelow (x : WithBot LawsonXuPt) (x : WithBot LawsonXuPt) := by
    intro x hx
    rw [Order.wayBelow_iff]
    intro D u hDne hDdir hDlub hxu
    let D₀ : Set LawsonXuPt := (↑) ⁻¹' D
    have hD₀ne : D₀.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : D ⊆ ({⊥} : Set (WithBot LawsonXuPt)) := fun d hd ↦ by
        cases d with
        | bot => rfl
        | coe y =>
          have hy : y ∈ D₀ := hd
          rw [hemp] at hy
          exact hy.elim
      have hDeq : D = {⊥} := subset_antisymm hsub (singleton_subset_iff.mpr
        (by obtain ⟨d₀, hd₀⟩ := hDne; cases hsub hd₀; exact hd₀))
      subst hDeq
      rw [hDlub.unique isLUB_singleton] at hxu
      exact WithBot.not_coe_le_bot x hxu
    have hD₀dir : DirectedOn (· ≤ ·) D₀ := fun x₁ hx₁ y₁ hy₁ ↦ by
      obtain ⟨w, hwD, hx₁w, hy₁w⟩ :=
        hDdir (x₁ : WithBot LawsonXuPt) hx₁ (y₁ : WithBot LawsonXuPt) hy₁
      cases w with
      | bot => exact absurd hx₁w (WithBot.not_coe_le_bot x₁)
      | coe c => exact ⟨c, hwD, WithBot.coe_le_coe.mp hx₁w, WithBot.coe_le_coe.mp hy₁w⟩
    obtain ⟨u₀, hu₀⟩ := instIsDirectedCompleteLawsonXuPt.exists_isLUB hD₀ne hD₀dir
    have hDlub₀ : IsLUB D (u₀ : WithBot LawsonXuPt) := by
      refine ⟨fun d hd ↦ ?_, fun v hv ↦ ?_⟩
      · cases d with
        | bot => exact bot_le
        | coe y => exact WithBot.coe_le_coe.mpr (hu₀.1 hd)
      · obtain ⟨y₀, hy₀⟩ := hD₀ne
        cases v with
        | bot => exact absurd (hv hy₀) (WithBot.not_coe_le_bot y₀)
        | coe v₀ =>
          exact WithBot.coe_le_coe.mpr (hu₀.2 fun y hy ↦ WithBot.coe_le_coe.mp (hv hy))
    rw [hDlub.unique hDlub₀] at hxu
    obtain ⟨d₀, hd₀, hxd₀⟩ := (Order.wayBelow_iff.mp (lawsonXuPt_wayBelow_self_of_ne_omega0 hx))
      u₀ hD₀ne hD₀dir hu₀ (WithBot.coe_le_coe.mp hxu)
    exact ⟨(d₀ : WithBot LawsonXuPt), hd₀, WithBot.coe_le_coe.mpr hxd₀⟩
  have ha_w0 : ∀ n : ℕ+,
      Order.WayBelow (LawsonXuPt.a n : WithBot LawsonXuPt)
        (LawsonXuPt.omega0 : WithBot LawsonXuPt) := fun n ↦
    (hcoe_wb (by simp)).mono le_rfl (WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_omega0 n))
  have hlub_w0 : IsLUB (range fun n : ℕ+ ↦ (LawsonXuPt.a n : WithBot LawsonXuPt))
      (LawsonXuPt.omega0 : WithBot LawsonXuPt) := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_omega0 n),
      fun v hv ↦ ?_⟩
    cases v with
    | bot => exact absurd (hv ⟨1, rfl⟩) (WithBot.not_coe_le_bot _)
    | coe _ => exact WithBot.coe_le_coe.mpr (lawsonXuPt_isLUB_range_a.2
        (by rintro _ ⟨n, rfl⟩; exact WithBot.coe_le_coe.mp (hv ⟨n, rfl⟩)))
  rw [Order.isAlgebraicPreorder_iff_wayBelow_self]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · exact ⟨⊥, hbot_wb ⊥, hbot_wb z⟩
  · cases z with
    | bot =>
      intro y₁ hy₁ y₂ hy₂
      have hy₁eq : y₁ = ⊥ := le_bot_iff.mp hy₁.2.le_of_preorder
      exact ⟨⊥, ⟨hbot_wb ⊥, hbot_wb ⊥⟩, hy₁eq.le, hy₂.2.le_of_preorder⟩
    | coe x =>
      by_cases hx : x = .omega0
      · subst hx
        intro y₁ hy₁ y₂ hy₂
        have hcase : ∀ y : WithBot LawsonXuPt,
            Order.WayBelow y y → Order.WayBelow y (LawsonXuPt.omega0 : WithBot LawsonXuPt) →
            y = ⊥ ∨ ∃ n : ℕ+, y = (LawsonXuPt.a n : WithBot LawsonXuPt) := by
          intro y hyy hyw
          cases y with
          | bot => exact Or.inl rfl
          | coe q =>
            have hqle : q ≤ .omega0 := WithBot.coe_le_coe.mp hyw.le_of_preorder
            cases q with
            | a n => exact Or.inr ⟨n, rfl⟩
            | b => simp at hqle
            | omega _ => simp at hqle
            | omega0 =>
              have hdir : DirectedOn (· ≤ ·)
                  (range fun n : ℕ+ ↦ (LawsonXuPt.a n : WithBot LawsonXuPt)) := by
                rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
                exact ⟨(LawsonXuPt.a (max i j) : WithBot LawsonXuPt), ⟨max i j, rfl⟩,
                  WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_a.mpr (le_max_left i j)),
                  WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_a.mpr (le_max_right i j))⟩
              obtain ⟨_, ⟨n, rfl⟩, hle⟩ :=
                (Order.wayBelow_iff.mp hyy) (LawsonXuPt.omega0 : WithBot LawsonXuPt)
                  (range_nonempty _) hdir hlub_w0 le_rfl
              have hnw0 := WithBot.coe_le_coe.mp hle
              simp at hnw0
        rcases hcase y₁ hy₁.1 hy₁.2 with rfl | ⟨m, rfl⟩
        · exact ⟨y₂, hy₂, bot_le, le_rfl⟩
        · rcases hcase y₂ hy₂.1 hy₂.2 with rfl | ⟨n, rfl⟩
          · exact ⟨(LawsonXuPt.a m : WithBot LawsonXuPt), hy₁, le_rfl, bot_le⟩
          · exact ⟨(LawsonXuPt.a (max m n) : WithBot LawsonXuPt),
              ⟨hcoe_wb (by simp), ha_w0 (max m n)⟩,
              WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_a.mpr (le_max_left m n)),
              WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_a.mpr (le_max_right m n))⟩
      · intro y₁ hy₁ y₂ hy₂
        exact ⟨(x : WithBot LawsonXuPt), ⟨hcoe_wb hx, hcoe_wb hx⟩,
          hy₁.2.le_of_preorder, hy₂.2.le_of_preorder⟩
  · cases z with
    | bot => exact ⟨fun _ hy ↦ hy.2.le_of_preorder, fun _ hv ↦ hv ⟨hbot_wb ⊥, hbot_wb ⊥⟩⟩
    | coe x =>
      by_cases hx : x = .omega0
      · subst hx
        exact ⟨fun _ hy ↦ hy.2.le_of_preorder, fun v hv ↦ hlub_w0.2 (by
          rintro _ ⟨n, rfl⟩
          exact hv ⟨hcoe_wb (by simp), ha_w0 n⟩)⟩
      · exact ⟨fun _ hy ↦ hy.2.le_of_preorder, fun _ hv ↦ hv ⟨hcoe_wb hx, hcoe_wb hx⟩⟩

/-- `WithBot LawsonXuPt` is meet-continuous. -/
theorem isMeetContinuous_withBot_lawsonXuPt :
    @Order.IsMeetContinuousDcpo (WithBot LawsonXuPt) _
      (isDirectedComplete_withBot LawsonXuPt) :=
  isMeetContinuous_withBot_iff.mp inferInstance

/-- The Scott space `WithScott (WithBot LawsonXuPt)` is sober. -/
theorem quasiSober_withScott_withBot_lawsonXuPt : QuasiSober (WithScott (WithBot LawsonXuPt)) :=
  quasiSober_withBot_iff.mp quasiSober_withScott_lawsonXuPt

/-- The Scott space `WithScott (WithBot LawsonXuPt)` is not a strong $d$-space. -/
theorem not_isStrongDSpace_withScott_withBot_lawsonXuPt :
    ¬ TopologicalSpace.IsStrongDSpace (WithScott (WithBot LawsonXuPt)) := by
  let _ : Order.IsDirectedComplete (WithBot LawsonXuPt) := isDirectedComplete_withBot LawsonXuPt
  refine not_isStrongDSpace_of_chain_obstruction
    (b := (LawsonXuPt.b : WithBot LawsonXuPt)) (u := (LawsonXuPt.omega0 : WithBot LawsonXuPt))
    (c := fun n ↦ (LawsonXuPt.a n : WithBot LawsonXuPt))
    (fun _ _ h ↦ WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_a.mpr h)) ?_
    (fun n ↦ ⟨(LawsonXuPt.omega n : WithBot LawsonXuPt),
      WithBot.coe_le_coe.mpr (lawsonXuPt_b_le_omega n),
      WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_omega.mpr le_rfl)⟩) ?_
  · refine ⟨by rintro _ ⟨n, rfl⟩; exact WithBot.coe_le_coe.mpr (lawsonXuPt_a_le_omega0 n),
      fun v hv ↦ ?_⟩
    cases v with
    | bot => exact absurd (hv ⟨1, rfl⟩) (WithBot.not_coe_le_bot _)
    | coe _ => exact WithBot.coe_le_coe.mpr (lawsonXuPt_isLUB_range_a.2
        (by rintro _ ⟨n, rfl⟩; exact WithBot.coe_le_coe.mp (hv ⟨n, rfl⟩)))
  · intro z hwz hbz
    cases z with
    | bot => exact WithBot.not_coe_le_bot _ hwz
    | coe z₀ =>
      have hb₀ : LawsonXuPt.b ≤ z₀ := WithBot.coe_le_coe.mp hbz
      rw [lawsonXuPt_omega0_le_iff.mp (WithBot.coe_le_coe.mp hwz)] at hb₀; simp at hb₀

/-! ### Conditional Sobriety Corollaries -/

private lemma continuous_scott_of_orderIso {α β : Type*} [Preorder α] [Preorder β] (g : α ≃o β) :
    @Continuous α β (scott α univ) (scott β univ) g := by
  let _ : TopologicalSpace α := scott α univ; have _ : IsScott α univ := ⟨rfl⟩
  let _ : TopologicalSpace β := scott β univ; have _ : IsScott β univ := ⟨rfl⟩
  exact (IsScott.scottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr fun _ _ _ _ hu ↦ by
      simpa [g.isLUB_image] using hu)

private lemma bottom_free_local_sq_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u) :
    scott (P × P) univ = @instTopologicalSpaceProd P P (scott P univ) (scott P univ) := by
  have hpi : scott (Bool → P) univ =
      @Pi.topologicalSpace Bool (fun _ ↦ P) (fun _ ↦ scott P univ) :=
    bottom_free_local_product_scott (fun _ : Bool ↦ P) (fun _ ↦ hlocal)
  let e : (P × P) ≃o (Bool → P) :=
    { toFun := fun p b ↦ Bool.casesOn b p.2 p.1
      invFun := fun f ↦ (f true, f false)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun b ↦ Bool.casesOn b rfl rfl
      map_rel_iff' := fun {p q} ↦
        ⟨fun h ↦ ⟨h true, h false⟩, fun h b ↦ Bool.casesOn b h.2 h.1⟩ }
  have he_scott : scott (P × P) univ = TopologicalSpace.induced e (scott (Bool → P) univ) := by
    let _ : TopologicalSpace (P × P) := scott (P × P) univ
    let _ : TopologicalSpace (Bool → P) := scott (Bool → P) univ
    refine le_antisymm
      (continuous_iff_le_induced.mp (continuous_scott_of_orderIso e)) fun U hU ↦ ?_
    rw [isOpen_induced_iff]
    exact ⟨e.symm ⁻¹' U, hU.preimage (continuous_scott_of_orderIso e.symm), by ext; simp⟩
  have he_prod : @instTopologicalSpaceProd P P (scott P univ) (scott P univ) =
      TopologicalSpace.induced e
        (@Pi.topologicalSpace Bool (fun _ ↦ P) (fun _ ↦ scott P univ)) := by
    let _ : TopologicalSpace P := scott P univ
    let homeo : P × P ≃ₜ (Bool → P) :=
      { toEquiv := e.toEquiv
        continuous_toFun := continuous_pi fun b ↦ Bool.casesOn b continuous_snd continuous_fst
        continuous_invFun := (continuous_apply true).prodMk (continuous_apply false) }
    exact homeo.isInducing.eq_induced
  rw [he_scott, hpi, ← he_prod]

/-- A countable meet-continuous dcpo in which every nonempty subset of every principal ideal has a
supremum in that ideal has a sober Scott space whenever `WithScott P` is a strong $d$-space. -/
theorem conditional_sobriety_of_strongDSpace {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u)
    [TopologicalSpace.IsStrongDSpace (WithScott P)] :
    QuasiSober (WithScott P) := by
  have hsq := bottom_free_local_sq_scott hlocal
  let _ : TopologicalSpace P := scott P univ; have _ : IsScott P univ := ⟨rfl⟩
  have hSP : TopologicalSpace.IsStrongDSpace P :=
    (Homeomorph.isStrongDSpace_iff (IsScott.withScottHomeomorph (α := P))).mp inferInstance
  have hsec := Topology.IsScott.isStrongDSpace_iff_dirSupClosed.mp hSP
  refine (quasiSober_iff_upperBoundSections_of_scott_sq hsq).mpr fun A _ hAcl x ↦ ?_
  rw [upperBoundSection_def]; exact hsec hAcl x

/-- A countable meet-continuous dcpo in which every nonempty subset of every principal ideal has a
supremum in that ideal has a sober Scott space whenever `WithScott P` satisfies Property R. -/
theorem conditional_sobriety_of_hasPropertyR {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u)
    [TopologicalSpace.HasPropertyR (WithScott P)] :
    QuasiSober (WithScott P) :=
  have := TopologicalSpace.HasPropertyR.isStrongDSpace (WithScott P)
  conditional_sobriety_of_strongDSpace hlocal

/-- A countable meet-continuous dcpo in which every nonempty subset of every principal ideal has a
supremum in that ideal has a sober Scott space whenever `WithScott P` is well-filtered and
compactly coherent. -/
theorem conditional_sobriety_of_wellFiltered_coherent {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u)
    [TopologicalSpace.IsWellFilteredSpace (WithScott P)]
    [TopologicalSpace.IsCompactCoherent (WithScott P)] :
    QuasiSober (WithScott P) :=
  have := TopologicalSpace.IsWellFilteredSpace.hasPropertyR (WithScott P)
  conditional_sobriety_of_hasPropertyR hlocal

/-- A countable meet-continuous dcpo in which every nonempty subset of every principal ideal has a
supremum in that ideal has a sober Scott space whenever `WithLawson P` is upper-semicompact. -/
theorem conditional_sobriety_of_upperSemicompact {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u)
    [Topology.IsLawson.IsUpperSemicompact (Topology.WithLawson P)] :
    QuasiSober (WithScott P) :=
  have := Topology.IsScott.hasPropertyR_of_isUpperSemicompact P
  conditional_sobriety_of_hasPropertyR hlocal

/-- If `P` is a countable meet-continuous dcpo in which every nonempty subset of every principal
ideal has a supremum in that ideal and every binary intersection `Set.Ici x ∩ Set.Ici y` is a
finite union of principal upper sets, then `WithScott P` is sober. -/
theorem sober_of_finite_upperBound_generators {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] [Order.IsMeetContinuousDcpo P] [Countable P]
    (hlocal : ∀ (r : P) (S : Set (Iic r)), S.Nonempty → ∃ u : Iic r, IsLUB S u)
    (hfin : ∀ x y : P, ∃ F : Finset P, Ici x ∩ Ici y = ⋃ z ∈ F, Ici z) :
    QuasiSober (WithScott P) := by
  let _ : TopologicalSpace P := scott P univ; have _ : IsScott P univ := ⟨rfl⟩
  have _ : TopologicalSpace.IsDSpace P := Topology.IsScott.isDSpace_of_isDirectedComplete P
  have hfin_ker : ∀ x y : P, ∃ F : Finset P,
      nhdsKer ({x} : Set P) ∩ nhdsKer ({y} : Set P) = ⋃ z ∈ F, nhdsKer ({z} : Set P) := fun x y ↦
    let ⟨F, hF⟩ := hfin x y
    ⟨F, by simpa only [IsScott.nhdsKer_singleton] using hF⟩
  have hRP : TopologicalSpace.HasPropertyR P :=
    TopologicalSpace.IsDSpace.hasPropertyR_of_finite_inter P hfin_ker
  have := (Homeomorph.hasPropertyR_iff (IsScott.withScottHomeomorph (α := P))).mpr hRP
  exact conditional_sobriety_of_hasPropertyR hlocal

end Papers.arxiv_2609_21274
