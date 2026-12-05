module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Vu, "V-numbers of symbolic powers of
   cover ideals of graphs", arXiv:2608.15268, https://arxiv.org/abs/2608.15268. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import Papers.arxiv_2608_15268.Defs

/-!
# Integer-Programming Criterion for Local V-Numbers of Symbolic Powers

This module proves Lemma `lem_criterion` (`vNumberSymbolic.tex:175-187`), characterizes the
minimal primes, associated primes, and symbolic powers of `SimpleGraph.coverIdeal`, and derives
the integer-programming formula Lemma `lem_int_prog` (`vNumberSymbolic.tex:266-279`) expressing
$v_P(J(G)^{(t)})$ as the minimum weight of a $P$-almost $t$-cover of $G$.

## Main declarations

* `Papers.«arxiv-2608.15268».symbolicPow_coordVarIdeal_eq_pow`: for a coordinate variable prime
  `P = coordVarIdeal k S` over a domain `k`, `P.symbolicPow t = P ^ t`.
* `Papers.«arxiv-2608.15268».associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal`:
  over `[Field k] [Finite V]`, associated primes and minimal primes of any squarefree monomial
  ideal coincide.
* `Papers.«arxiv-2608.15268».colon_minimalSymbolicPow_monomial_eq_iff` (Lemma `lem_criterion`):
  for a nonzero squarefree monomial ideal `I`, `P ∈ I.associatedPrimes`, and `1 ≤ t`,
  `I.minimalSymbolicPow t : x^α = P` iff `deg_P(α) = t - 1` and `deg_Q(α) ≥ t` for all
  `Q ∈ I.associatedPrimes` with `Q ≠ P`.
* `Papers.«arxiv-2608.15268».associatedPrimes_coverIdeal`,
  `Papers.«arxiv-2608.15268».associatedPrimes_minimalSymbolicPow_coverIdeal`,
  `Papers.«arxiv-2608.15268».minimalSymbolicPow_coverIdeal`,
  `Papers.«arxiv-2608.15268».minimalSymbolicPow_one_coverIdeal`: associated primes, symbolic power
  intersection formula, and degree-1 symbolic power identity for `SimpleGraph.coverIdeal`.
* `Papers.«arxiv-2608.15268».localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf`
  (Lemma `lem_int_prog`): integer-programming characterization of $v_P(J(G)^{(t)})$ via
  $P$-almost $t$-covers.

## Source correspondence

* `vNumberSymbolic.tex:175-215` (Lemma `lem_criterion`):
  `colon_minimalSymbolicPow_monomial_eq_iff`.
* `vNumberSymbolic.tex:258-261`: `minimalSymbolicPow_coverIdeal`.
* `vNumberSymbolic.tex:266-282` (Lemma `lem_int_prog`):
  `localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf`,
  `localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover`,
  `exists_isPAlmostCover_sum_eq_localVNumber`.
-/

public section

namespace Papers.arxiv_2608_15268

/-! ### 1. Powers and symbolic powers of coordinate variable primes -/

section CoordVarPowers

private lemma mem_coordVarIdeal_pow_of_monomial {V k : Type*} [CommSemiring k] [Nontrivial k]
    [Fintype V] {S : Set V} {t : ℕ} {α : V →₀ ℕ}
    (hdeg : t ≤ primeDegree (MvPolynomial.coordVarIdeal k S) α) :
    MvPolynomial.monomial α (1 : k) ∈ MvPolynomial.coordVarIdeal k S ^ t := by
  classical
  induction t generalizing α with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ t ih =>
    have hpos : 0 < primeDegree (MvPolynomial.coordVarIdeal k S) α := by omega
    rw [primeDegree_coordVarIdeal] at hpos
    obtain ⟨v, _, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hvS : v ∈ S := by
      by_contra hvnot
      simp [hvnot] at hv_ne
    have hαv : 1 ≤ α v := by
      simp only [hvS, ↓reduceIte] at hv_ne
      exact Nat.one_le_iff_ne_zero.mpr hv_ne
    let α' : V →₀ ℕ := α - Finsupp.single v 1
    have hα_eq : α = Finsupp.single v 1 + α' := by
      ext u
      by_cases hu : u = v
      · subst hu
        simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [α', hu]
    have hdeg' : t ≤ primeDegree (MvPolynomial.coordVarIdeal k S) α' := by
      have hsum := primeDegree_add (MvPolynomial.coordVarIdeal k S) (Finsupp.single v 1) α'
      rw [← hα_eq, primeDegree_single_one] at hsum
      have hXv : (MvPolynomial.X v : MvPolynomial V k) ∈ MvPolynomial.coordVarIdeal k S :=
        MvPolynomial.coordVarIdeal_def k S ▸ Ideal.subset_span ⟨v, hvS, rfl⟩
      simp only [hXv, ↓reduceIte] at hsum
      omega
    have hmul : MvPolynomial.monomial α (1 : k) =
        MvPolynomial.X v * MvPolynomial.monomial α' 1 := by
      rw [hα_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul, pow_succ']
    exact Ideal.mul_mem_mul
      (MvPolynomial.coordVarIdeal_def k S ▸ Ideal.subset_span ⟨v, hvS, rfl⟩) (ih hdeg')

/-- Over `[CommSemiring k] [Nontrivial k] [Fintype V]`, `f ∈ (coordVarIdeal k S) ^ t` if and only
if every monomial `α ∈ f.support` has `primeDegree (coordVarIdeal k S) α ≥ t`. -/
theorem mem_coordVarIdeal_pow_iff {V k : Type*} [CommSemiring k] [Nontrivial k] [Fintype V]
    {S : Set V} {t : ℕ} {f : MvPolynomial V k} :
    f ∈ MvPolynomial.coordVarIdeal k S ^ t ↔
      ∀ α ∈ f.support, t ≤ primeDegree (MvPolynomial.coordVarIdeal k S) α := by
  classical
  constructor
  · intro hf
    induction t generalizing f with
    | zero =>
      intro α _
      exact Nat.zero_le _
    | succ t ih =>
      rw [pow_succ'] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb α hα ↦ ?_) (fun x y hx hy α hα ↦ ?_)
      · obtain ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hα)
        have h1 : 1 ≤ primeDegree (MvPolynomial.coordVarIdeal k S) β₁ := by
          obtain ⟨v, hvS, hv_ne⟩ := (MvPolynomial.mem_coordVarIdeal_iff k).mp ha β₁ hβ₁
          rw [primeDegree_coordVarIdeal]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans'
            (by simp only [hvS, ↓reduceIte]; exact Nat.one_le_iff_ne_zero.mpr hv_ne)
        have h2 : t ≤ primeDegree (MvPolynomial.coordVarIdeal k S) β₂ := ih hb β₂ hβ₂
        rw [primeDegree_add]
        omega
      · rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
        · exact hx α h
        · exact hy α h
  · intro hf
    rw [← f.support_sum_monomial_coeff]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hterm : MvPolynomial.monomial α (f.coeff α) =
        MvPolynomial.C (f.coeff α) * MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hterm]
    exact Ideal.mul_mem_left _ _ (mem_coordVarIdeal_pow_of_monomial (hf α hα))

/-- If `s ∉ coordVarIdeal k S` and `s * f ∈ (coordVarIdeal k S) ^ t` over a domain `k` and
finite variable type `V`, then `f ∈ (coordVarIdeal k S) ^ t`. -/
theorem mem_coordVarIdeal_pow_of_mul_notMem {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
    {S : Set V} {t : ℕ} {s f : MvPolynomial V k} (hs : s ∉ MvPolynomial.coordVarIdeal k S)
    (hsf : s * f ∈ MvPolynomial.coordVarIdeal k S ^ t) :
    f ∈ MvPolynomial.coordVarIdeal k S ^ t := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hf
  rw [mem_coordVarIdeal_pow_iff] at hf
  push Not at hf
  let P := MvPolynomial.coordVarIdeal k S
  have hs_supp : (s.support.filter fun β ↦ primeDegree P β = 0).Nonempty := by
    have hnot : s ∉ P := hs
    rw [MvPolynomial.mem_coordVarIdeal_iff] at hnot
    push Not at hnot
    obtain ⟨β, hβ_supp, hβ_zero⟩ := hnot
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ_supp, ?_⟩⟩
    rw [primeDegree_coordVarIdeal]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · exact hβ_zero v hv
    · rfl
  have hf_supp : f.support.Nonempty := by
    obtain ⟨α, hα, _⟩ := hf
    exact ⟨α, hα⟩
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ := f.support.exists_min_image (primeDegree P) hf_supp
  let d₁ : ℕ := primeDegree P α₀
  have hd₁_lt : d₁ < t := by
    obtain ⟨α, hα, hα_lt⟩ := hf
    exact (hα₀_min α hα).trans_lt hα_lt
  let s₀ : MvPolynomial V k :=
    ∑ β ∈ s.support with primeDegree P β = 0, MvPolynomial.monomial β (s.coeff β)
  let f₀ : MvPolynomial V k :=
    ∑ α ∈ f.support with primeDegree P α = d₁, MvPolynomial.monomial α (f.coeff α)
  have hs₀_ne : s₀ ≠ 0 := by
    obtain ⟨β₀, hβ₀⟩ := hs_supp
    have hβ₀_supp := (Finset.mem_filter.mp hβ₀).1
    intro h0
    have hc : s₀.coeff β₀ = 0 := congrArg (fun p : MvPolynomial V k ↦ p.coeff β₀) h0
    have hcoeff : s₀.coeff β₀ = s.coeff β₀ := by
      simp only [s₀, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β₀]
      · simp
      · intro β _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot
        exact (hnot hβ₀).elim
    rw [hcoeff] at hc
    exact MvPolynomial.mem_support_iff.mp hβ₀_supp hc
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hc : f₀.coeff α₀ = 0 := congrArg (fun p : MvPolynomial V k ↦ p.coeff α₀) h0
    have hcoeff : f₀.coeff α₀ = f.coeff α₀ := by
      simp only [f₀, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨hα₀_mem, rfl⟩)).elim
    rw [hcoeff] at hc
    exact MvPolynomial.mem_support_iff.mp hα₀_mem hc
  obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hs₀_ne hf₀_ne)
  have hγ_deg : primeDegree P γ = d₁ := by
    obtain ⟨β, hβ, α, hα, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul s₀ f₀ hγ)
    have hβ0 : primeDegree P β = 0 := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hβ
      simp only [s₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      have hzero : (∑ β' ∈ s.support with primeDegree P β' = 0,
          if β' = β then s.coeff β' else 0) = 0 := by
        refine Finset.sum_eq_zero fun β' hβ' ↦ ?_
        rw [ite_eq_right]
        rintro rfl
        exact hne (Finset.mem_filter.mp hβ').2
      exact hc hzero
    have hαd : primeDegree P α = d₁ := by
      by_contra hne
      have hc := MvPolynomial.mem_support_iff.mp hα
      simp only [f₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      have hzero : (∑ α' ∈ f.support with primeDegree P α' = d₁,
          if α' = α then f.coeff α' else 0) = 0 := by
        refine Finset.sum_eq_zero fun α' hα' ↦ ?_
        rw [ite_eq_right]
        rintro rfl
        exact hne (Finset.mem_filter.mp hα').2
      exact hc hzero
    rw [primeDegree_add, hβ0, hαd, zero_add]
  have hcoeff_eq : (s * f).coeff γ = (s₀ * f₀).coeff γ := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = γ := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : s.coeff pq.1 = 0
    · have hs0c : s₀.coeff pq.1 = 0 := by
        simp only [s₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact Finset.sum_eq_zero fun β' _ ↦ by
          split_ifs with h
          · exact h ▸ hp0
          · rfl
      rw [hp0, hs0c, zero_mul, zero_mul]
    · by_cases hq0 : f.coeff pq.2 = 0
      · have hf0c : f₀.coeff pq.2 = 0 := by
          simp only [f₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          exact Finset.sum_eq_zero fun α' _ ↦ by
            split_ifs with h
            · exact h ▸ hq0
            · rfl
        rw [hq0, hf0c, mul_zero, mul_zero]
      · have hp_supp : pq.1 ∈ s.support := MvPolynomial.mem_support_iff.mpr hp0
        have hq_supp : pq.2 ∈ f.support := MvPolynomial.mem_support_iff.mpr hq0
        have hsum_deg : primeDegree P pq.1 + primeDegree P pq.2 = d₁ := by
          rw [← primeDegree_add, hpq_eq, hγ_deg]
        have hq_ge : d₁ ≤ primeDegree P pq.2 := hα₀_min pq.2 hq_supp
        have hp_deg : primeDegree P pq.1 = 0 := by omega
        have hq_deg : primeDegree P pq.2 = d₁ := by omega
        have hs0c : s₀.coeff pq.1 = s.coeff pq.1 := by
          simp only [s₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single pq.1]
          · simp
          · intro β' _ hne; exact ite_eq_right hne
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hp_supp, hp_deg⟩)).elim
        have hf0c : f₀.coeff pq.2 = f.coeff pq.2 := by
          simp only [f₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single pq.2]
          · simp
          · intro α' _ hne; exact ite_eq_right hne
          · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hq_supp, hq_deg⟩)).elim
        rw [hs0c, hf0c]
  have hγ_sf : γ ∈ (s * f).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp hγ
  have hge := (mem_coordVarIdeal_pow_iff.mp hsf) γ hγ_sf
  change t ≤ primeDegree P γ at hge
  omega

/-- Over an integral domain `k` and finite variable type `V`, powers `(coordVarIdeal k S) ^ t`
are saturated with respect to `(coordVarIdeal k S).primeCompl`. -/
theorem isSaturatedBy_primeCompl_coordVarIdeal_pow {V k : Type*} [CommRing k] [IsDomain k]
    [Finite V] (S : Set V) (t : ℕ) :
    (MvPolynomial.coordVarIdeal k S ^ t).IsSaturatedBy
      (@Ideal.primeCompl _ _ (MvPolynomial.coordVarIdeal k S)
        (MvPolynomial.isPrime_coordVarIdeal k S)) := by
  rw [Submodule.isSaturatedBy_def]
  intro s hs f hsf
  rw [smul_eq_mul] at hsf
  exact mem_coordVarIdeal_pow_of_mul_notMem hs hsf

/-- Over `[CommRing k] [IsDomain k] [Finite V]`, the symbolic power
`(coordVarIdeal k S).symbolicPow t` coincides with the ordinary power `(coordVarIdeal k S) ^ t`. -/
theorem symbolicPow_coordVarIdeal_eq_pow {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
    (S : Set V) (t : ℕ) :
    @Ideal.symbolicPow (MvPolynomial V k) _ (MvPolynomial.coordVarIdeal k S)
        (MvPolynomial.isPrime_coordVarIdeal k S) t =
      MvPolynomial.coordVarIdeal k S ^ t := by
  rw [Ideal.symbolicPow_def]
  exact Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp
    (isSaturatedBy_primeCompl_coordVarIdeal_pow S t)

end CoordVarPowers

/-! ### 2. Associated primes and minimal symbolic powers of squarefree monomial ideals -/

section SquarefreeAssociated

private lemma X_mem_coordVarIdeal_iff {V k : Type*} [CommSemiring k] [Nontrivial k]
    (S : Set V) (v : V) :
    (MvPolynomial.X v : MvPolynomial V k) ∈ MvPolynomial.coordVarIdeal k S ↔ v ∈ S := by
  refine ⟨fun h ↦ ?_,
    fun hv ↦ MvPolynomial.coordVarIdeal_def k S ▸ Ideal.subset_span ⟨v, hv, rfl⟩⟩
  rw [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_X] at h
  obtain ⟨w, hwS, hne⟩ := h (Finsupp.single v 1) (Finset.mem_singleton_self _)
  exact (Finsupp.single_apply_ne_zero.mp hne).1.symm ▸ hwS

private lemma coordVarIdeal_le_coordVarIdeal_iff {V k : Type*} [CommSemiring k] [Nontrivial k]
    {S T : Set V} :
    MvPolynomial.coordVarIdeal k S ≤ MvPolynomial.coordVarIdeal k T ↔ S ⊆ T := by
  constructor
  · intro hle v hv
    exact (X_mem_coordVarIdeal_iff T v).mp (hle ((X_mem_coordVarIdeal_iff S v).mpr hv))
  · intro hsub
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (X_mem_coordVarIdeal_iff T v).mpr (hsub hv)

private lemma coordVarIdeal_inj {V k : Type*} [CommSemiring k] [Nontrivial k]
    {S T : Set V} :
    MvPolynomial.coordVarIdeal k S = MvPolynomial.coordVarIdeal k T ↔ S = T := by
  simp only [le_antisymm_iff, coordVarIdeal_le_coordVarIdeal_iff]

private lemma prod_X_notMem_of_isPrime {V k : Type*} [CommSemiring k] {q : Ideal (MvPolynomial V k)}
    (hq : q.IsPrime) {S : Finset V} (hS : ∀ i ∈ S, (MvPolynomial.X i : MvPolynomial V k) ∉ q) :
    MvPolynomial.squarefreeMonomial k S ∉ q := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [MvPolynomial.squarefreeMonomial_empty]
    exact fun h1 ↦ hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)
  | insert a s ha ih =>
    rw [MvPolynomial.squarefreeMonomial_insert k ha]
    exact fun hmul ↦ (hq.mem_or_mem hmul).elim (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma stanleyReisnerIdeal_le_coordVarIdeal_of_mem {V k : Type*} [CommSemiring k]
    [Nontrivial k] (Δ : LowerSet (Set V)) {M : Set V} (hM : M ∈ Δ) :
    MvPolynomial.stanleyReisnerIdeal k Δ ≤ MvPolynomial.coordVarIdeal k Mᶜ := by
  intro f hf
  rw [MvPolynomial.mem_coordVarIdeal_iff]
  intro β hβ
  by_contra! hzero
  have hsub : (β.support : Set V) ⊆ M := by
    intro v hv
    by_contra hvM
    exact Finsupp.mem_support_iff.mp hv (hzero v hvM)
  have hmem : (β.support : Set V) ∈ Δ := Δ.lower hsub hM
  exact (MvPolynomial.mem_stanleyReisnerIdeal_iff k).mp hf β hβ hmem

private lemma exists_mem_coordVarIdeal_compl_le_of_stanleyReisnerIdeal_le {V k : Type*}
    [CommSemiring k] [Nontrivial k] [Finite V] {Δ : LowerSet (Set V)}
    {Q : Ideal (MvPolynomial V k)} (hQ : Q.IsPrime)
    (hIQ : MvPolynomial.stanleyReisnerIdeal k Δ ≤ Q) :
    ∃ M ∈ Δ, MvPolynomial.coordVarIdeal k Mᶜ ≤ Q := by
  classical
  let M : Set V := { v : V | (MvPolynomial.X v : MvPolynomial V k) ∉ Q }
  have hM : M ∈ Δ := by
    by_contra hnot
    let S : Finset V := M.toFinite.toFinset
    have hS_coe : (S : Set V) = M := Set.Finite.coe_toFinset _
    have hmem : MvPolynomial.squarefreeMonomial k S ∈ MvPolynomial.stanleyReisnerIdeal k Δ :=
      MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k (by rwa [hS_coe])
    exact prod_X_notMem_of_isPrime hQ
      (fun v hv ↦ by simpa [M] using (Set.Finite.mem_toFinset _).mp hv) (hIQ hmem)
  refine ⟨M, hM, ?_⟩
  rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact not_not.mp hv

private lemma minimalPrimes_stanleyReisnerIdeal {V k : Type*} [CommSemiring k] [Nontrivial k]
    [NoZeroDivisors k] [Finite V] (Δ : LowerSet (Set V)) :
    (MvPolynomial.stanleyReisnerIdeal k Δ).minimalPrimes =
      (fun M : Set V ↦ MvPolynomial.coordVarIdeal k Mᶜ) '' Δ.facets := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  ext P
  constructor
  · intro hP
    obtain ⟨N, hN, hNP⟩ :=
      exists_mem_coordVarIdeal_compl_le_of_stanleyReisnerIdeal_le hP.isPrime hP.le
    let S : Finset (Finset V) :=
      Finset.univ.filter fun K : Finset V ↦ (K : Set V) ∈ Δ ∧ N ⊆ (K : Set V)
    have hS_ne : S.Nonempty := ⟨N.toFinite.toFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Set.Finite.coe_toFinset]; exact ⟨hN, Set.Subset.rfl⟩⟩⟩
    obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := S.exists_max_image Finset.card hS_ne
    obtain ⟨hM_Δ, hNM⟩ := (Finset.mem_filter.mp hM₀_mem).2
    have hM_fac : (M₀ : Set V) ∈ Δ.facets := by
      rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff]
      refine ⟨hM_Δ, fun K hK hMK ↦ ?_⟩
      let K₀ : Finset V := K.toFinite.toFinset
      have hK₀_mem : K₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [K₀]; rw [Set.Finite.coe_toFinset]; exact ⟨hK, hNM.trans hMK⟩⟩
      have hsub : M₀ ⊆ K₀ := fun v hv ↦ by
        rw [Set.Finite.mem_toFinset]
        exact hMK hv
      have hcard : K₀.card ≤ M₀.card := hM₀_max K₀ hK₀_mem
      have heq : M₀ = K₀ := Finset.eq_of_subset_of_card_le hsub hcard
      intro v hvK
      rw [heq]
      exact (Set.Finite.mem_toFinset K.toFinite).mpr hvK
    have hMP : MvPolynomial.coordVarIdeal k (M₀ : Set V)ᶜ ≤ P :=
      (coordVarIdeal_le_coordVarIdeal_iff.mpr (Set.compl_subset_compl.mpr hNM)).trans hNP
    have hPM : P ≤ MvPolynomial.coordVarIdeal k (M₀ : Set V)ᶜ :=
      hP.2 ⟨MvPolynomial.isPrime_coordVarIdeal k _,
        stanleyReisnerIdeal_le_coordVarIdeal_of_mem Δ hM_Δ⟩ hMP
    exact ⟨(M₀ : Set V), hM_fac, le_antisymm hMP hPM⟩
  · rintro ⟨M, hM, rfl⟩
    have hMfac := LowerSet.mem_facets_iff.mp hM
    have hM_Δ : M ∈ Δ := (LowerSet.isFacet_iff.mp hMfac).1
    refine ⟨⟨MvPolynomial.isPrime_coordVarIdeal k _,
      stanleyReisnerIdeal_le_coordVarIdeal_of_mem Δ hM_Δ⟩, fun Q ⟨hQ_prime, hIQ⟩ hQM ↦ ?_⟩
    obtain ⟨N, hN, hNQ⟩ :=
      exists_mem_coordVarIdeal_compl_le_of_stanleyReisnerIdeal_le hQ_prime hIQ
    have hNM_compl : Nᶜ ⊆ Mᶜ := coordVarIdeal_le_coordVarIdeal_iff.mp (hNQ.trans hQM)
    have hMN : M ⊆ N := Set.compl_subset_compl.mp hNM_compl
    have hNM : N ⊆ M := (LowerSet.isFacet_iff.mp hMfac).2 hN hMN
    exact (coordVarIdeal_le_coordVarIdeal_iff.mpr (Set.compl_subset_compl.mpr hNM)).trans hNQ

private lemma finset_inf_le_of_isPrime {R ι : Type*} [CommSemiring R] {P : Ideal R}
    (hP : P.IsPrime) {s : Finset ι} (f : ι → Ideal R) :
    s.inf f ≤ P ↔ ∃ i ∈ s, f i ≤ P := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨i, hi, hiP⟩ ↦ (Finset.inf_le hi).trans hiP⟩
  by_contra! hnot
  have hnot' : ∀ i : ι, ∃ y : R, i ∈ s → y ∈ f i ∧ y ∉ P := by
    intro i
    by_cases hi : i ∈ s
    · have h := hnot i hi
      rw [IsConcreteLE.le_iff] at h
      push Not at h
      obtain ⟨y, hy1, hy2⟩ := h
      exact ⟨y, fun _ ↦ ⟨hy1, hy2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose x hx using hnot'
  have hprod_mem : (∏ i ∈ s, x i) ∈ s.inf f := by
    rw [Submodule.mem_finsetInf]
    intro i hi
    exact (Finset.mul_prod_erase s x hi).symm ▸
      (f i).mul_mem_right _ (hx i hi).1
  have hprod_P : (∏ i ∈ s, x i) ∈ P := hle hprod_mem
  obtain ⟨i, hi, hiP⟩ := hP.prod_mem_iff.mp hprod_P
  exact (hx i hi).2 hiP

private lemma finite_minimalPrimes_of_isSquarefreeMonomialIdeal {V k : Type*} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I) :
    I.minimalPrimes.Finite := by
  rw [← MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI,
    minimalPrimes_stanleyReisnerIdeal]
  exact (Set.toFinite _).image _

/-- Over `[Field k] [Finite V]`, the associated primes and minimal primes of any squarefree
monomial ideal `I` coincide. -/
theorem associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal {V k : Type*} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I) :
    I.associatedPrimes = I.minimalPrimes := by
  classical
  ext P
  constructor
  · intro hP
    have hP_quot : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
      Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP
    have hP_prime : P.IsPrime := hP_quot.isPrime
    obtain ⟨_, α, hα⟩ := hI.isMonomialIdeal.exists_monomial_colon_eq_of_isAssociatedPrime hP_quot
    let m : MvPolynomial V k := MvPolynomial.monomial α 1
    have hI_eq_sInf : I = sInf I.minimalPrimes := by
      rw [Ideal.sInf_minimalPrimes, hI.isRadical.radical]
    have hmin_fin : I.minimalPrimes.Finite :=
      finite_minimalPrimes_of_isSquarefreeMonomialIdeal hI
    let s₀ : Finset (Ideal (MvPolynomial V k)) :=
      hmin_fin.toFinset.filter (fun Q ↦ m ∉ Q)
    have hP_eq_inf : P = s₀.inf id := by
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf fun Q hQ ↦ ?_
        have hQ_min : Q ∈ I.minimalPrimes :=
          hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
        have hm_notQ : m ∉ Q := (Finset.mem_filter.mp hQ).2
        intro r hr
        rw [← hα, Submodule.mem_colon_singleton, smul_eq_mul] at hr
        have hrmQ : r * m ∈ Q := hQ_min.le hr
        exact (hQ_min.isPrime.mem_or_mem hrmQ).resolve_right hm_notQ
      · intro r hr
        rw [Submodule.mem_finsetInf] at hr
        rw [← hα, Submodule.mem_colon_singleton, smul_eq_mul, hI_eq_sInf, Ideal.mem_sInf]
        intro Q hQ_min
        by_cases hmQ : m ∈ Q
        · exact Q.mul_mem_left r hmQ
        · have hQs₀ : Q ∈ s₀ :=
            Finset.mem_filter.mpr ⟨hmin_fin.mem_toFinset.mpr hQ_min, hmQ⟩
          exact Q.mul_mem_right m (hr Q hQs₀)
    have hs₀_ne : s₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hP_prime.ne_top
      rw [hP_eq_inf, hemp, Finset.inf_empty]
    obtain ⟨Q, hQ_s₀, hQ_le⟩ :=
      (finset_inf_le_of_isPrime hP_prime id).mp hP_eq_inf.ge
    have hQ_eq : P = Q := le_antisymm (hP_eq_inf.le.trans (Finset.inf_le hQ_s₀)) hQ_le
    have hQ_min : Q ∈ I.minimalPrimes :=
      hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ_s₀).1
    exact hQ_eq ▸ hQ_min
  · intro hP
    rw [← MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI] at hP ⊢
    rw [minimalPrimes_stanleyReisnerIdeal] at hP
    obtain ⟨M, hM, rfl⟩ := hP
    have hMfac := LowerSet.mem_facets_iff.mp hM
    let S : Finset V := M.toFinite.toFinset
    have hS_coe : (S : Set V) = M := Set.Finite.coe_toFinset _
    let m : MvPolynomial V k := MvPolynomial.squarefreeMonomial k S
    have hcol : (MvPolynomial.stanleyReisnerIdeal k
        (MvPolynomial.stanleyReisnerComplex I)).colon ({m} : Set (MvPolynomial V k)) =
        MvPolynomial.coordVarIdeal k Mᶜ := by
      refine le_antisymm (fun f hf ↦ ?_) ?_
      · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
        by_contra hf_not
        rw [MvPolynomial.mem_coordVarIdeal_iff] at hf_not
        push Not at hf_not
        obtain ⟨β, hβ_supp, hβ_sub⟩ := hf_not
        have hmul_supp : β + (S.sum fun i ↦ Finsupp.single i 1) ∈ (f * m).support := by
          have hm_eq : m = MvPolynomial.monomial (S.sum fun i ↦ Finsupp.single i 1) (1 : k) :=
            MvPolynomial.squarefreeMonomial_eq_monomial k S
          rw [hm_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul_monomial, mul_one]
          exact MvPolynomial.mem_support_iff.mp hβ_supp
        have hmem := (MvPolynomial.mem_stanleyReisnerIdeal_iff k).mp hf _ hmul_supp
        apply hmem
        refine (MvPolynomial.stanleyReisnerComplex I).lower (fun x hx ↦ ?_)
          (LowerSet.isFacet_iff.mp hMfac).1
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply] at hx
        by_cases hxM : x ∈ M
        · exact hxM
        · exfalso
          have hx1 : β x = 0 := hβ_sub x hxM
          have hx2 : (S.sum fun i ↦ Finsupp.single i (1 : ℕ)) x = 0 := by
            rw [← Finsupp.notMem_support_iff, MvPolynomial.support_finset_sum_single_one]
            rwa [← Finset.mem_coe, hS_coe]
          omega
      · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
        have hvS : v ∉ S := by rwa [← Finset.mem_coe, hS_coe]
        rw [← MvPolynomial.squarefreeMonomial_insert k hvS]
        refine MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal k ?_
        rw [Finset.coe_insert, hS_coe]
        intro hins
        have hsub := (LowerSet.isFacet_iff.mp hMfac).2 hins (Set.subset_insert v M)
        exact hv (hsub (Set.mem_insert v M))
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨MvPolynomial.isPrime_coordVarIdeal k Mᶜ, m, hcol.symm⟩

/-- Over `[Field k] [Finite V]`, every associated prime of a squarefree monomial ideal `I`
equals `coordVarIdeal k T` for some `T : Set V`, so its `t`-th symbolic power coincides with its
`t`-th ordinary power. -/
theorem symbolicPow_eq_pow_of_mem_associatedPrimes {V k : Type*} [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} [P.IsPrime] (hI : MvPolynomial.IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.associatedPrimes) (t : ℕ) :
    P.symbolicPow t = P ^ t := by
  have hP_quot : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
    Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP
  have hP_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hP_quot
  rw [Ideal.symbolicPow_def]
  refine Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp ?_
  rw [Submodule.isSaturatedBy_def]
  intro s hs f hsf
  have hs' : s ∉ P := hs
  rw [smul_eq_mul] at hsf
  rw [hP_eq] at hs' hsf ⊢
  exact mem_coordVarIdeal_pow_of_mul_notMem hs' hsf

/-- For a squarefree monomial ideal `I` over `[Field k] [Finite V]`,
`I.minimalSymbolicPow t = ⨅ P ∈ I.associatedPrimes, P ^ t`. -/
theorem minimalSymbolicPow_eq_iInf_associatedPrimes {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I) (t : ℕ) :
    I.minimalSymbolicPow t = ⨅ P ∈ I.associatedPrimes, P ^ t := by
  rw [Ideal.minimalSymbolicPow_def]
  refine le_antisymm (le_iInf₂ fun P hP ↦ ?_) (le_iInf fun p ↦ ?_)
  · have hP_min : P ∈ I.minimalPrimes :=
      (associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal hI) ▸ hP
    have hP_pow := @symbolicPow_eq_pow_of_mem_associatedPrimes _ _ _ _ I P
      hP_min.isPrime hI hP t
    rw [← hP_pow]
    exact iInf_le (fun q : I.minimalPrimes ↦ q.1.symbolicPow t) ⟨P, hP_min⟩
  · have hp_ass : p.1 ∈ I.associatedPrimes :=
      (associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal hI).symm ▸ p.2
    rw [symbolicPow_eq_pow_of_mem_associatedPrimes hI hp_ass t]
    exact iInf₂_le p.1 hp_ass

/-- For a squarefree monomial ideal `I` over `[Field k] [Finite V]`, `I.minimalSymbolicPow t` is a
monomial ideal. -/
theorem isMonomialIdeal_minimalSymbolicPow {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I) (t : ℕ) :
    MvPolynomial.IsMonomialIdeal (I.minimalSymbolicPow t) := by
  rw [minimalSymbolicPow_eq_iInf_associatedPrimes hI t]
  refine MvPolynomial.isMonomialIdeal_iInf fun P ↦ MvPolynomial.isMonomialIdeal_iInf fun hP ↦ ?_
  have hP_quot : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
    Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP
  exact (hI.isMonomialIdeal.isMonomialIdeal_of_isAssociatedPrime hP_quot).pow t

end SquarefreeAssociated

/-! ### 3. Monomial reduction of local v-numbers and Lemma `lem_criterion` -/

section Criterion

/-- If a monomial ideal `I` and homogeneous polynomial `f` of degree `d` satisfy
`I.colon {f} = coordVarIdeal k T` over a field `k`, then some exponent `α ∈ f.support` (hence of
degree `d`) already realizes `I.colon {monomial α 1} = coordVarIdeal k T`. -/
theorem exists_monomial_colon_eq_of_isHomogeneous_colon {V k : Type*} [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) {T : Set V}
    {d : ℕ} {f : MvPolynomial V k} (hf : f.IsHomogeneous d)
    (hcol : I.colon ({f} : Set (MvPolynomial V k)) = MvPolynomial.coordVarIdeal k T) :
    ∃ α ∈ f.support, α.degree = d ∧
      I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
        MvPolynomial.coordVarIdeal k T := by
  classical
  let P := MvPolynomial.coordVarIdeal k T
  have hP_prime : P.IsPrime := MvPolynomial.isPrime_coordVarIdeal k T
  have hP_le (α : V →₀ ℕ) (hα : α ∈ f.support) :
      P ≤ I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) := by
    dsimp only [P]
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvT, rfl⟩
    have hvP : MvPolynomial.X v ∈ I.colon ({f} : Set (MvPolynomial V k)) := by
      rw [hcol, MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨v, hvT, rfl⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X] at hvP
    have hsupp : Finsupp.single v 1 + α ∈
        (MvPolynomial.monomial (Finsupp.single v 1) 1 * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hα
    have hmon := hI.mem_iff.mp hvP _ hsupp
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact hmon
  by_cases hex : ∃ α ∈ f.support,
      I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) = P
  · obtain ⟨α, hα_supp, hα_col⟩ := hex
    have hdeg : α.degree = d := by
      have hne0 := MvPolynomial.mem_support_iff.mp hα_supp
      have hw := hf hne0
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hw
    exact ⟨α, hα_supp, hdeg, hα_col⟩
  · push Not at hex
    have hstrict : ∀ α : V →₀ ℕ,
        ∃ g : MvPolynomial V k,
          α ∈ f.support →
            g ∈ I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) ∧
              g ∉ P := by
      intro α
      by_cases hα : α ∈ f.support
      · have hex' : ∃ g : MvPolynomial V k,
            g ∈ I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) ∧ g ∉ P := by
          by_contra! hsub
          exact hex α hα (le_antisymm hsub (hP_le α hα))
        obtain ⟨g₀, hg₀⟩ := hex'
        exact ⟨g₀, fun _ ↦ hg₀⟩
      · exact ⟨0, fun h ↦ absurd h hα⟩
    choose g hg using hstrict
    let G : MvPolynomial V k := ∏ α ∈ f.support, g α
    have hG_notP : G ∉ P := by
      intro hGP
      obtain ⟨α, hα_supp, hα_P⟩ := hP_prime.prod_mem_iff.mp hGP
      exact (hg α hα_supp).2 hα_P
    have hGf_mem : G * f ∈ I := by
      have hsum : G * f = ∑ α ∈ f.support, G * MvPolynomial.monomial α (f.coeff α) := by
        conv_lhs => rw [← f.support_sum_monomial_coeff, Finset.mul_sum]
      rw [hsum]
      refine Ideal.sum_mem I fun α hα ↦ ?_
      have hm : MvPolynomial.monomial α (f.coeff α) =
          MvPolynomial.C (f.coeff α) * MvPolynomial.monomial α 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hterm : G * MvPolynomial.monomial α (f.coeff α) =
          (MvPolynomial.C (f.coeff α) * ∏ β ∈ f.support.erase α, g β) *
            (g α * MvPolynomial.monomial α 1) := by
        have hG_eq : G = (∏ β ∈ f.support.erase α, g β) * g α := by
          rw [mul_comm]
          exact (Finset.mul_prod_erase f.support g hα).symm
        rw [hG_eq, hm]
        ring
      rw [hterm]
      exact I.mul_mem_left _ (Submodule.mem_colon_singleton.mp (hg α hα).1)
    have hG_P : G ∈ P := by
      dsimp only [P]
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
      exact hGf_mem
    exact (hG_notP hG_P).elim

/-- **Lemma `lem_criterion` (`vNumberSymbolic.tex:175-187`)**.
Let `I` be a nonzero squarefree monomial ideal in `MvPolynomial V k` over a field `k` with finite
variable set `V`, let `P ∈ I.associatedPrimes`, and let `t ≥ 1`. For any nonzero monomial
`monomial α c` (`c ≠ 0`), `I.minimalSymbolicPow t : monomial α c = P` if and only if
`primeDegree P α = t - 1` and `primeDegree Q α ≥ t` for every `Q ∈ I.associatedPrimes` with
`Q ≠ P`. -/
theorem colon_minimalSymbolicPow_monomial_eq_iff {V k : Type*} [Field k] [Fintype V]
    {I P : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I)
    (hne : I ≠ ⊥) (hP : P ∈ I.associatedPrimes) {t : ℕ} (ht : 1 ≤ t) {c : k} (hc : c ≠ 0)
    (α : V →₀ ℕ) :
    (I.minimalSymbolicPow t).colon ({MvPolynomial.monomial α c} : Set (MvPolynomial V k)) = P ↔
      primeDegree P α = t - 1 ∧ ∀ Q ∈ I.associatedPrimes, Q ≠ P → t ≤ primeDegree Q α := by
  classical
  have hP_quot : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
    Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP
  have hP_prime : P.IsPrime := hP_quot.isPrime
  have hP_eq : P = MvPolynomial.coordVarIdeal k {v : V | MvPolynomial.X v ∈ P} :=
    hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hP_quot
  have hcol_c :
      (I.minimalSymbolicPow t).colon ({MvPolynomial.monomial α c} : Set (MvPolynomial V k)) =
        (I.minimalSymbolicPow t).colon ({MvPolynomial.monomial α 1} : Set (MvPolynomial V k)) := by
    ext f
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
    have hm_eq : MvPolynomial.monomial α c = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hm_eq, ← mul_assoc, mul_comm f (MvPolynomial.C c), mul_assoc]
    constructor
    · intro h
      have hinv := (I.minimalSymbolicPow t).mul_mem_left (MvPolynomial.C c⁻¹) h
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hinv
    · intro h
      exact (I.minimalSymbolicPow t).mul_mem_left (MvPolynomial.C c) h
  rw [hcol_c]
  constructor
  · intro hcol
    have hnotI : MvPolynomial.monomial α (1 : k) ∉ I.minimalSymbolicPow t := by
      intro hmem
      apply hP_prime.ne_top
      rw [← hcol, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
      exact hmem
    have hQ_ge : ∀ Q ∈ I.associatedPrimes, Q ≠ P → t ≤ primeDegree Q α := by
      intro Q hQ hQP
      have hQ_quot : Q ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
        Ideal.ideal_associatedPrimes_eq_quotient I ▸ hQ
      have hQ_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hQ_quot
      have hP_min : P ∈ I.minimalPrimes :=
        (associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal hI) ▸ hP
      have hQ_min : Q ∈ I.minimalPrimes :=
        (associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal hI) ▸ hQ
      have hnot_le : ¬ P ≤ Q := fun hle ↦ hQP (le_antisymm (hQ_min.2 hP_min.1 hle) hle)
      have hex_v : ∃ v : V, (MvPolynomial.X v : MvPolynomial V k) ∈ P ∧
          (MvPolynomial.X v : MvPolynomial V k) ∉ Q := by
        by_contra! hall
        apply hnot_le
        rw [hP_eq, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨v, hvP, rfl⟩
        exact hall v hvP
      obtain ⟨v, hvP, hvnotQ⟩ := hex_v
      have hX_mul : MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈
          I.minimalSymbolicPow t :=
        Submodule.mem_colon_singleton.mp (hcol.symm ▸ hvP)
      rw [minimalSymbolicPow_eq_iInf_associatedPrimes hI t] at hX_mul
      simp only [Ideal.mem_iInf] at hX_mul
      have hX_mul_Q : MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ Q ^ t := hX_mul Q hQ
      rw [hQ_eq] at hX_mul_Q hvnotQ
      have hmon_Q := mem_coordVarIdeal_pow_of_mul_notMem hvnotQ hX_mul_Q
      rw [mem_coordVarIdeal_pow_iff] at hmon_Q
      rw [hQ_eq]
      exact hmon_Q α (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    have hnotP : MvPolynomial.monomial α (1 : k) ∉ P ^ t := by
      intro hmemP
      apply hnotI
      rw [minimalSymbolicPow_eq_iInf_associatedPrimes hI t]
      simp only [Ideal.mem_iInf]
      intro Q hQ
      by_cases hQP : Q = P
      · exact hQP ▸ hmemP
      · have hQ_quot : Q ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
          Ideal.ideal_associatedPrimes_eq_quotient I ▸ hQ
        have hQ_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hQ_quot
        rw [hQ_eq, mem_coordVarIdeal_pow_iff]
        intro β hβ
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hβ
        subst hβ
        rw [← hQ_eq]
        exact hQ_ge Q hQ hQP
    have hP_lt : primeDegree P α < t := by
      by_contra! hge
      apply hnotP
      rw [hP_eq, mem_coordVarIdeal_pow_iff]
      intro β hβ
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hβ
      subst hβ
      rwa [← hP_eq]
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hI_le_P : I ≤ P :=
        (associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal hI ▸ hP).le
      exact hne (le_bot_iff.mp (hbot ▸ hI_le_P))
    have hex_v : ∃ v : V, (MvPolynomial.X v : MvPolynomial V k) ∈ P := by
      by_contra! hall
      apply hP_ne_bot
      rw [hP_eq, MvPolynomial.coordVarIdeal_def, Ideal.span_eq_bot]
      rintro _ ⟨v, hv, rfl⟩
      exact absurd hv (hall v)
    obtain ⟨v, hvP⟩ := hex_v
    have hX_mul : MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈
        I.minimalSymbolicPow t :=
      Submodule.mem_colon_singleton.mp (hcol.symm ▸ hvP)
    rw [minimalSymbolicPow_eq_iInf_associatedPrimes hI t] at hX_mul
    simp only [Ideal.mem_iInf] at hX_mul
    have hX_mul_P : MvPolynomial.X v * MvPolynomial.monomial α (1 : k) ∈ P ^ t := hX_mul P hP
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hP_eq,
      mem_coordVarIdeal_pow_iff] at hX_mul_P
    have hge_add := hX_mul_P (Finsupp.single v 1 + α)
      (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
    rw [← hP_eq, primeDegree_add, primeDegree_single_one] at hge_add
    simp only [hvP, ↓reduceIte] at hge_add
    exact ⟨by omega, hQ_ge⟩
  · rintro ⟨hdegP, hdegQ⟩
    refine le_antisymm (fun f hf ↦ ?_) ?_
    · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
      rw [minimalSymbolicPow_eq_iInf_associatedPrimes hI t] at hf
      simp only [Ideal.mem_iInf] at hf
      have hfP : f * MvPolynomial.monomial α (1 : k) ∈ P ^ t := hf P hP
      by_contra hfnotP
      rw [hP_eq] at hfP hfnotP
      have hmon_P := mem_coordVarIdeal_pow_of_mul_notMem hfnotP hfP
      rw [mem_coordVarIdeal_pow_iff] at hmon_P
      have hge := hmon_P α (by rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
      rw [← hP_eq] at hge
      omega
    · rw [hP_eq, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hvP, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul,
        minimalSymbolicPow_eq_iInf_associatedPrimes hI t]
      simp only [Ideal.mem_iInf]
      intro Q hQ
      have hQ_quot : Q ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) :=
        Ideal.ideal_associatedPrimes_eq_quotient I ▸ hQ
      have hQ_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hQ_quot
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hQ_eq,
        mem_coordVarIdeal_pow_iff]
      intro β hβ
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hβ
      subst hβ
      rw [← hQ_eq, primeDegree_add]
      by_cases hQP : Q = P
      · have hvQ : (MvPolynomial.X v : MvPolynomial V k) ∈ Q := hQP ▸ hvP
        rw [primeDegree_single_one]
        simp only [hvQ, ↓reduceIte]
        rw [hQP, hdegP]
        omega
      · have hge := hdegQ Q hQ hQP
        omega

end Criterion

/-! ### 4. Cover ideal associated primes, symbolic powers, and Lemma `lem_int_prog` -/

section CoverIdealProg

/-- For any simple graph `G`, `G.coverIdeal k` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_coverIdeal {V k : Type*} [CommSemiring k] (G : SimpleGraph V) :
    MvPolynomial.IsSquarefreeMonomialIdeal (G.coverIdeal k) := by
  rw [SimpleGraph.coverIdeal_def]
  exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal k _

/-- For any finite vertex type `V` and nontrivial semiring `k`, `G.coverIdeal k ≠ ⊥`. -/
theorem coverIdeal_ne_bot {V k : Type*} [CommSemiring k] [Nontrivial k] [Finite V]
    (G : SimpleGraph V) : G.coverIdeal k ≠ ⊥ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro hbot
  have hmem : MvPolynomial.squarefreeMonomial k (Finset.univ : Finset V) ∈ G.coverIdeal k := by
    rw [SimpleGraph.squarefreeMonomial_mem_coverIdeal_iff, Finset.coe_univ]
    exact SimpleGraph.isVertexCover_univ
  rw [hbot, Ideal.mem_bot, MvPolynomial.squarefreeMonomial_eq_monomial] at hmem
  have hc := congrArg (fun p : MvPolynomial V k ↦
    p.coeff (Finset.univ.sum fun i ↦ Finsupp.single i 1)) hmem
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
  exact one_ne_zero hc

/-- Minimal primes of `G.coverIdeal k` are precisely the edge coordinate primes
`coordVarIdeal k {i, j}` for `G.Adj i j`. -/
theorem minimalPrimes_coverIdeal {V k : Type*} [CommSemiring k] [Nontrivial k] [NoZeroDivisors k]
    [Finite V] (G : SimpleGraph V) (P : Ideal (MvPolynomial V k)) :
    P ∈ (G.coverIdeal k).minimalPrimes ↔
      ∃ i j : V, G.Adj i j ∧ P = MvPolynomial.coordVarIdeal k ({i, j} : Set V) := by
  classical
  have hedge_le {u v : V} (huv : G.Adj u v) :
      G.coverIdeal k ≤ MvPolynomial.coordVarIdeal k ({u, v} : Set V) := by
    rw [SimpleGraph.coverIdeal_eq_iInf_span_pair_X]
    refine iInf_le_of_le u (iInf_le_of_le v (iInf_le_of_le huv ?_))
    rw [MvPolynomial.coordVarIdeal_def, Set.image_pair]
  have hexists_edge {Q : Ideal (MvPolynomial V k)} (hQ_prime : Q.IsPrime)
      (hIQ : G.coverIdeal k ≤ Q) :
      ∃ u v : V, G.Adj u v ∧ MvPolynomial.coordVarIdeal k ({u, v} : Set V) ≤ Q := by
    let W : Set V := { w : V | (MvPolynomial.X w : MvPolynomial V k) ∉ Q }
    have hnot_vc : ¬ G.IsVertexCover W := by
      intro hvc
      have hmem : MvPolynomial.squarefreeMonomial k W.toFinite.toFinset ∈ G.coverIdeal k := by
        rw [SimpleGraph.squarefreeMonomial_mem_coverIdeal_iff, Set.Finite.coe_toFinset]
        exact hvc
      exact prod_X_notMem_of_isPrime hQ_prime (fun i hi ↦ by
        simpa [W] using (Set.Finite.mem_toFinset _).mp hi) (hIQ hmem)
    rw [SimpleGraph.IsVertexCover] at hnot_vc
    push Not at hnot_vc
    obtain ⟨u, v, huv, hu, hv⟩ := hnot_vc
    refine ⟨u, v, huv, ?_⟩
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, (rfl | rfl), rfl⟩
    · exact not_not.mp hu
    · exact not_not.mp hv
  constructor
  · intro hP
    obtain ⟨u, v, huv, hle⟩ := hexists_edge hP.isPrime hP.le
    exact ⟨u, v, huv, le_antisymm
      (hP.2 ⟨MvPolynomial.isPrime_coordVarIdeal k _, hedge_le huv⟩ hle) hle⟩
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨⟨MvPolynomial.isPrime_coordVarIdeal k _, hedge_le hij⟩, fun Q ⟨hQ_prime, hIQ⟩ hQP ↦ ?_⟩
    obtain ⟨u, v, huv, hle⟩ := hexists_edge hQ_prime hIQ
    have hsub : ({u, v} : Set V) ⊆ {i, j} :=
      coordVarIdeal_le_coordVarIdeal_iff.mp (hle.trans hQP)
    have heq : ({u, v} : Set V) = {i, j} := by
      ext w
      constructor
      · exact fun hw ↦ hsub hw
      · rintro (rfl | rfl)
        · rcases hsub (Or.inl rfl) with rfl | rfl <;>
          rcases hsub (Or.inr rfl) with rfl | rfl
          · exact (huv.ne rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (huv.ne rfl).elim
        · rcases hsub (Or.inl rfl) with rfl | rfl <;>
          rcases hsub (Or.inr rfl) with rfl | rfl
          · exact (huv.ne rfl).elim
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact (huv.ne rfl).elim
    exact heq ▸ hle

/-- Associated primes of `G.coverIdeal k` are precisely the edge coordinate primes
`coordVarIdeal k {i, j}` for `G.Adj i j`. -/
theorem associatedPrimes_coverIdeal {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) (P : Ideal (MvPolynomial V k)) :
    P ∈ (G.coverIdeal k).associatedPrimes ↔
      ∃ i j : V, G.Adj i j ∧ P = MvPolynomial.coordVarIdeal k ({i, j} : Set V) := by
  rw [associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal
    (isSquarefreeMonomialIdeal_coverIdeal G)]
  exact minimalPrimes_coverIdeal G P

/-- The `t`-th symbolic power of `G.coverIdeal k` coincides with the intersection of `t`-th powers
`(x_u, x_v) ^ t` over all edges `{u, v}` of `G`. -/
theorem minimalSymbolicPow_coverIdeal {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) (t : ℕ) :
    (G.coverIdeal k).minimalSymbolicPow t =
      ⨅ (u : V) (v : V) (_ : G.Adj u v),
        MvPolynomial.coordVarIdeal k ({u, v} : Set V) ^ t := by
  rw [minimalSymbolicPow_eq_iInf_associatedPrimes (isSquarefreeMonomialIdeal_coverIdeal G) t]
  refine le_antisymm (le_iInf fun u ↦ le_iInf fun v ↦ le_iInf fun huv ↦ ?_) (le_iInf₂ fun P hP ↦ ?_)
  · exact iInf₂_le (MvPolynomial.coordVarIdeal k ({u, v} : Set V))
      ((associatedPrimes_coverIdeal G _).mpr ⟨u, v, huv, rfl⟩)
  · obtain ⟨u, v, huv, rfl⟩ := (associatedPrimes_coverIdeal G P).mp hP
    exact iInf_le_of_le u (iInf_le_of_le v (iInf_le _ huv))

/-- For `t ≥ 1`, the associated primes of `(G.coverIdeal k).minimalSymbolicPow t` coincide with
the associated primes of `G.coverIdeal k`. -/
theorem associatedPrimes_minimalSymbolicPow_coverIdeal {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ((G.coverIdeal k).minimalSymbolicPow t).associatedPrimes =
      (G.coverIdeal k).associatedPrimes := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  ext P
  constructor
  · intro hP
    let I_t := (G.coverIdeal k).minimalSymbolicPow t
    have hI_t_mon : MvPolynomial.IsMonomialIdeal I_t :=
      isMonomialIdeal_minimalSymbolicPow (isSquarefreeMonomialIdeal_coverIdeal G) t
    have hP_quot : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I_t) :=
      Ideal.ideal_associatedPrimes_eq_quotient I_t ▸ hP
    have hP_prime : P.IsPrime := hP_quot.isPrime
    obtain ⟨_, α, hα⟩ := hI_t_mon.exists_monomial_colon_eq_of_isAssociatedPrime hP_quot
    let m : MvPolynomial V k := MvPolynomial.monomial α 1
    have hmin_fin : (G.coverIdeal k).minimalPrimes.Finite :=
      finite_minimalPrimes_of_isSquarefreeMonomialIdeal (isSquarefreeMonomialIdeal_coverIdeal G)
    let s₀ : Finset (Ideal (MvPolynomial V k)) :=
      hmin_fin.toFinset.filter (fun Q ↦ m ∉ Q ^ t)
    have hI_t_eq : I_t =
        ⨅ Q ∈ (G.coverIdeal k).minimalPrimes, Q ^ t := by
      change (G.coverIdeal k).minimalSymbolicPow t = _
      rw [minimalSymbolicPow_eq_iInf_associatedPrimes (isSquarefreeMonomialIdeal_coverIdeal G) t,
        associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal
          (isSquarefreeMonomialIdeal_coverIdeal G)]
    have hP_eq_inf : P = s₀.inf (fun Q ↦ (Q ^ t).colon ({m} : Set (MvPolynomial V k))) := by
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf fun Q hQ ↦ ?_
        have hQ_min : Q ∈ (G.coverIdeal k).minimalPrimes :=
          hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
        intro r hr
        rw [← hα, Submodule.mem_colon_singleton, smul_eq_mul, hI_t_eq] at hr
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        simp only [Ideal.mem_iInf] at hr
        exact hr Q hQ_min
      · intro r hr
        rw [Submodule.mem_finsetInf] at hr
        rw [← hα, Submodule.mem_colon_singleton, smul_eq_mul, hI_t_eq]
        simp only [Ideal.mem_iInf]
        intro Q hQ_min
        by_cases hmQ : m ∈ Q ^ t
        · exact (Q ^ t).mul_mem_left r hmQ
        · have hQs₀ : Q ∈ s₀ :=
            Finset.mem_filter.mpr ⟨hmin_fin.mem_toFinset.mpr hQ_min, hmQ⟩
          exact Submodule.mem_colon_singleton.mp (hr Q hQs₀)
    have hs₀_ne : s₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hP_prime.ne_top
      rw [hP_eq_inf, hemp, Finset.inf_empty]
    obtain ⟨Q, hQ_s₀, hQ_le⟩ :=
      (finset_inf_le_of_isPrime hP_prime fun Q : Ideal (MvPolynomial V k) ↦
        (Q ^ t).colon ({m} : Set (MvPolynomial V k))).mp hP_eq_inf.ge
    have hQ_min : Q ∈ (G.coverIdeal k).minimalPrimes :=
      hmin_fin.mem_toFinset.mp (Finset.mem_filter.mp hQ_s₀).1
    have hm_notQ : m ∉ Q ^ t := (Finset.mem_filter.mp hQ_s₀).2
    have hQ_ass : Q ∈ (G.coverIdeal k).associatedPrimes := by
      rwa [associatedPrimes_eq_minimalPrimes_of_isSquarefreeMonomialIdeal
        (isSquarefreeMonomialIdeal_coverIdeal G)]
    have hQ_quot : Q ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.coverIdeal k) :=
      Ideal.ideal_associatedPrimes_eq_quotient (G.coverIdeal k) ▸ hQ_ass
    have hQ_eq :=
      (isSquarefreeMonomialIdeal_coverIdeal G).isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
        hQ_quot
    have hcol_le_Q : (Q ^ t).colon ({m} : Set (MvPolynomial V k)) ≤ Q := by
      intro r hr
      by_contra hrnotQ
      have hrm : r * m ∈ Q ^ t := by
        simpa [smul_eq_mul] using Submodule.mem_colon_singleton.mp hr
      rw [hQ_eq] at hrm hrnotQ
      exact hm_notQ (hQ_eq ▸ mem_coordVarIdeal_pow_of_mul_notMem hrnotQ hrm)
    have hQt_le_col : Q ^ t ≤ (Q ^ t).colon ({m} : Set (MvPolynomial V k)) := fun r hr ↦
      Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using (Q ^ t).mul_mem_right m hr)
    have hQP_le : Q ≤ P := hP_prime.le_of_pow_le (hQt_le_col.trans hQ_le)
    have hPQ_le : P ≤ Q := (hP_eq_inf.le.trans (Finset.inf_le hQ_s₀)).trans hcol_le_Q
    exact (le_antisymm hPQ_le hQP_le) ▸ hQ_ass
  · intro hP
    obtain ⟨i, j, hij, rfl⟩ := (associatedPrimes_coverIdeal G P).mp hP
    obtain ⟨a, ha⟩ := exists_isPAlmostCover (G := G) hij.ne t
    rw [isPAlmostCover_iff] at ha
    let α : V →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    have hcol : ((G.coverIdeal k).minimalSymbolicPow t).colon
        ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
        MvPolynomial.coordVarIdeal k ({i, j} : Set V) := by
      rw [colon_minimalSymbolicPow_monomial_eq_iff (isSquarefreeMonomialIdeal_coverIdeal G)
        (coverIdeal_ne_bot G) hP ht one_ne_zero α]
      refine ⟨?_, fun Q hQ hQP ↦ ?_⟩
      · rw [primeDegree_coordVarIdeal_pair hij.ne]
        simpa [α] using ha.1
      · obtain ⟨u, v, huv, rfl⟩ := (associatedPrimes_coverIdeal G Q).mp hQ
        rw [primeDegree_coordVarIdeal_pair huv.ne]
        have hne_pair : s(u, v) ≠ s(i, j) := by
          intro hpair
          apply hQP
          have hset : ({u, v} : Set V) = {i, j} := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Set.pair_comm u v
          rw [hset]
        simpa [α] using ha.2 huv hne_pair
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨MvPolynomial.isPrime_coordVarIdeal k _, MvPolynomial.monomial α 1, hcol.symm⟩

/-- **Lemma `lem_int_prog` (`vNumberSymbolic.tex:266-279`)**:
For an edge `G.Adj i j` and `t ≥ 1`, `localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
(coordVarIdeal k {i, j})` equals the minimum total weight `∑ v, a v` over all $P$-almost
$t$-covers `a` of `G`. -/
theorem localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf {V k : Type*} [Field k] [Fintype V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) =
      ((sInf { s : ℕ | ∃ a : V → ℕ, IsPAlmostCover G i j t a ∧ (∑ v : V, a v) = s } : ℕ) : ℕ∞) := by
  let P := MvPolynomial.coordVarIdeal k ({i, j} : Set V)
  have hP_ass : P ∈ (G.coverIdeal k).associatedPrimes :=
    (associatedPrimes_coverIdeal G P).mpr ⟨i, j, hij, rfl⟩
  have hS_ne : { s : ℕ | ∃ a : V → ℕ, IsPAlmostCover G i j t a ∧ (∑ v : V, a v) = s }.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := exists_isPAlmostCover (G := G) hij.ne t
    exact ⟨∑ v : V, a₀ v, a₀, ha₀, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hasum⟩ := Nat.sInf_mem hS_ne
    rw [isPAlmostCover_iff] at ha
    let α : V →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    have hhom : (MvPolynomial.monomial α (1 : k)).IsHomogeneous (∑ v : V, a v) := by
      refine MvPolynomial.isHomogeneous_monomial 1 ?_
      rw [Finsupp.degree_apply]
      have hsub := Finset.sum_subset (Finset.subset_univ α.support)
        (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv)
      simpa [α] using hsub
    have hcol : ((G.coverIdeal k).minimalSymbolicPow t).colon
        ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
      rw [colon_minimalSymbolicPow_monomial_eq_iff (isSquarefreeMonomialIdeal_coverIdeal G)
        (coverIdeal_ne_bot G) hP_ass ht one_ne_zero α]
      refine ⟨?_, fun Q hQ hQP ↦ ?_⟩
      · rw [primeDegree_coordVarIdeal_pair hij.ne]
        simpa [α] using ha.1
      · obtain ⟨u, v, huv, rfl⟩ := (associatedPrimes_coverIdeal G Q).mp hQ
        rw [primeDegree_coordVarIdeal_pair huv.ne]
        have hne_pair : s(u, v) ≠ s(i, j) := by
          intro hpair
          apply hQP
          have hset : ({u, v} : Set V) = {i, j} := by
            rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Set.pair_comm u v
          rw [hset]
        simpa [α] using ha.2 huv hne_pair
    rw [← hasum]
    exact localVNumber_le_of_isHomogeneous_colon hhom hcol
  · rw [le_localVNumber_iff]
    intro d f hf hcol
    obtain ⟨α, _, hdeg, hcol_mon⟩ := exists_monomial_colon_eq_of_isHomogeneous_colon
      (isMonomialIdeal_minimalSymbolicPow (isSquarefreeMonomialIdeal_coverIdeal G) t) hf hcol
    rw [colon_minimalSymbolicPow_monomial_eq_iff (isSquarefreeMonomialIdeal_coverIdeal G)
      (coverIdeal_ne_bot G) hP_ass ht one_ne_zero α] at hcol_mon
    have ha : IsPAlmostCover G i j t (fun v ↦ α v) := by
      refine isPAlmostCover_iff.mpr ⟨?_, fun u v huv hne ↦ ?_⟩
      · have h1 := hcol_mon.1
        rwa [primeDegree_coordVarIdeal_pair hij.ne] at h1
      · have hQ_ass : MvPolynomial.coordVarIdeal k ({u, v} : Set V) ∈
            (G.coverIdeal k).associatedPrimes :=
          (associatedPrimes_coverIdeal G _).mpr ⟨u, v, huv, rfl⟩
        have hQP : MvPolynomial.coordVarIdeal k ({u, v} : Set V) ≠ P := by
          intro heq
          have hset := coordVarIdeal_inj.mp heq
          apply hne
          have hu_mem : u ∈ ({i, j} : Set V) := hset ▸ Set.mem_insert u {v}
          have hv_mem : v ∈ ({i, j} : Set V) := hset ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
          rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
          · exact (huv.ne rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv.ne rfl).elim
        have h2 := hcol_mon.2 _ hQ_ass hQP
        rwa [primeDegree_coordVarIdeal_pair huv.ne] at h2
    have hsum : (∑ v : V, α v) = d := by
      rw [← hdeg, Finsupp.degree_apply]
      exact (Finset.sum_subset (Finset.subset_univ α.support)
        (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv)).symm
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨fun v ↦ α v, ha, hsum⟩)

/-- Upper bound half of Lemma `lem_int_prog`: any $P$-almost $t$-cover `a` of `G` gives an upper
bound `localVNumber ((G.coverIdeal k).minimalSymbolicPow t) (coordVarIdeal k {i, j}) ≤ ∑ v, a v`.
-/
theorem localVNumber_coverIdeal_symbolicPow_le_of_isPAlmostCover {V k : Type*} [Field k]
    [Fintype V] (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t)
    {a : V → ℕ} (ha : IsPAlmostCover G i j t a) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) ≤ (∑ v : V, a v : ℕ) := by
  rw [localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf G hij ht]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨a, ha, rfl⟩)

/-- Attainment half of Lemma `lem_int_prog`: for any edge `G.Adj i j` and `t ≥ 1`, there exists
a $P$-almost $t$-cover `a` of `G` achieving `localVNumber`. -/
theorem exists_isPAlmostCover_sum_eq_localVNumber {V k : Type*} [Field k] [Fintype V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) :
    ∃ a : V → ℕ, IsPAlmostCover G i j t a ∧
      ((∑ v : V, a v : ℕ) : ℕ∞) =
        localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
          (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) := by
  have hS_ne : { s : ℕ | ∃ a : V → ℕ, IsPAlmostCover G i j t a ∧ (∑ v : V, a v) = s }.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := exists_isPAlmostCover (G := G) hij.ne t
    exact ⟨∑ v : V, a₀ v, a₀, ha₀, rfl⟩
  obtain ⟨a, ha, hasum⟩ := Nat.sInf_mem hS_ne
  refine ⟨a, ha, ?_⟩
  rw [localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf G hij ht, hasum]

/-- For an edge `G.Adj i j` and `t ≥ 1`, `localVNumber` of `J(G)^{(t)}` at `(x_i, x_j)` is
finite (`≠ ⊤`). -/
theorem localVNumber_minimalSymbolicPow_coverIdeal_ne_top {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) {t : ℕ} (ht : 1 ≤ t) :
    localVNumber ((G.coverIdeal k).minimalSymbolicPow t)
        (MvPolynomial.coordVarIdeal k ({i, j} : Set V)) ≠ ⊤ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf G hij ht]
  exact ENat.natCast_ne_top _

/-- For any reduced commutative ring `k`, `(G.coverIdeal k).minimalSymbolicPow 1` coincides
with `G.coverIdeal k`. -/
theorem minimalSymbolicPow_one_coverIdeal {V k : Type*} [CommRing k] [IsReduced k]
    (G : SimpleGraph V) :
    (G.coverIdeal k).minimalSymbolicPow 1 = G.coverIdeal k := by
  rw [Ideal.minimalSymbolicPow_one_eq_radical, (SimpleGraph.isRadical_coverIdeal k G).radical]

end CoverIdealProg

end Papers.arxiv_2608_15268

end
