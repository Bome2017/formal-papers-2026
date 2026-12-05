module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.OddCompositeK2Structure

/-!
# Odd Composite Groups $\Gamma(\mathbb{Z}_{p_1^{n_1} \cdots p_k^{n_k}})$: General-$k$ Structure

Formalization of the Section 8 general-$k$ structure theorem of `arXiv:2603.19669v1` (*Structural
and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) on both
`poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))` and `poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))`
for pairwise distinct odd primes `p : Fin k → ℕ` (`2 < p i`, `1 ≤ n i`):

1. **Multi-factor orders & adjacency**: splitting `addOrderOf x = ∏ i, addOrderOf (x i)` and
   characterization of `IsAddPEdge (p i)` and `Adj` in `∀ i : Fin k, ZMod (p i ^ n i)`.
2. **Zero component $C^{(0)}$ & disconnectedness**: connectedness iff `∀ i, n i = 1`,
   disconnectedness iff `∃ i, 2 ≤ n i`, and isomorphism of the `0`-component with
   `poeAddGraph (ZMod (∏ i, p i))` of cardinality `∏ i, p i`.
3. **Unified higher-component theorem**: every vertex `u` outside $C^{(0)}$ generates a two-piece
   coset component `(u + Ω) ∪ (-u + Ω)` of cardinality `2 * ∏ i, p i` that is
   `((∑ i, p i) - k)`-regular (equivalently `∑ i, (p i - 1)`-regular).
4. **General-$k$ structure theorems (product and cyclic CRT forms)**: decomposition into
   `C^{(0)} ≃g poeAddGraph (ZMod (∏ i, p i))` and `((∏ i, p i ^ (n i - 1)) - 1) / 2` regular
   components of size `2 * ∏ i, p i` and degree `(∑ i, p i) - k` (repairing Erratum 5).

## Source correspondence

- `POE_GROUP_WISE.tex`, Introduction item 6 (line 101) and Section 8 general-$k$ theorem
  (lines 2222–2228).

## Formalization Notes

- **Erratum 5** (`POE_GROUP_WISE.tex`, line 101 and Section 8 Theorem, line 2223): states the
  number of higher regular components as `(p₁^{n₁-1} ⋯ pₖ^{nₖ-1}) / 2`, omitting `- 1` in the
  numerator (an odd numerator is never divisible by `2`). Proved with exact count
  `((∏ i, p i ^ (n i - 1)) - 1) / 2` (and total component count `+ 1`).
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Multi-Factor Orders and Adjacency Characterization -/

section MultiFactorOrdersAndAdj

/-- Pairwise distinct primes raise to pairwise coprime prime powers. -/
theorem pairwise_coprime_prime_pow {k : ℕ} (p n : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    Pairwise (Function.onFun Nat.Coprime fun i ↦ p i ^ n i) := fun _ _ hij ↦
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _) (hp _)).mpr (hpair hij))

private lemma exists_addOrderOf_prime_pow_coord {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ n)) :
    ∃ a ≤ n, addOrderOf x = p ^ a :=
  (Nat.dvd_prime_pow hp).mp (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x)

/-- Additive order in `∀ i : Fin k, ZMod (p i ^ n i)` factors as the product of coordinate
orders. -/
theorem addOrderOf_pi_odd_prime_pow_eq_prod {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x : ∀ i : Fin k, ZMod (p i ^ n i)) :
    addOrderOf x = ∏ i : Fin k, addOrderOf (x i) := by
  have : ∀ i : Fin k, NeZero (p i ^ n i) := fun i ↦ ⟨pow_ne_zero (n i) (hp i).ne_zero⟩
  exact addOrderOf_pi_zmod_eq_prod (fun i ↦ p i ^ n i)
    (pairwise_coprime_prime_pow p n hp hpair) x

/-- Characterization of `p i`-edges in `poeAddGraph (∀ j : Fin k, ZMod (p j ^ n j))`. -/
theorem poeAddGraph_pi_prime_pow_isAddPEdge_iff {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) (i : Fin k)
    (x y : ∀ j : Fin k, ZMod (p j ^ n j)) :
    IsAddPEdge (p i) x y ↔
      x ≠ y ∧ addOrderOf (x i + y i) = p i ∧ ∀ j ≠ i, x j + y j = 0 := by
  rw [isAddPEdge_iff, addOrderOf_pi_odd_prime_pow_eq_prod p n hp hpair (x + y)]
  refine and_congr Iff.rfl ⟨fun hprod ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · have hpi_dvd : p i ∣ ∏ j : Fin k, addOrderOf ((x + y) j) := hprod ▸ dvd_rfl
    obtain ⟨m, _, hm⟩ := (Prime.dvd_finsetProd_iff (hp i).prime _).mp hpi_dvd
    have hm_pow : p i ∣ p m ^ n m := hm.trans (by
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard ((x + y) m))
    have hm_eq : m = i := by_contra fun hne ↦ hpair hne
      (((hp m).eq_one_or_self_of_dvd (p i) ((hp i).dvd_of_dvd_pow hm_pow)).resolve_left
        (hp i).ne_one).symm
    subst m
    have hdvd_i : addOrderOf (x i + y i) ∣ p i :=
      (Finset.dvd_prod_of_mem (fun j ↦ addOrderOf ((x + y) j)) (Finset.mem_univ i)).trans
        hprod.dvd
    have hi_eq : addOrderOf (x i + y i) = p i := Nat.dvd_antisymm hdvd_i hm
    have hsplit : p i * ∏ j ∈ Finset.univ.erase i, addOrderOf ((x + y) j) = p i * 1 := by
      have hmul := Finset.mul_prod_erase Finset.univ (fun j ↦ addOrderOf ((x + y) j))
        (Finset.mem_univ i)
      rw [hprod, show addOrderOf ((x + y) i) = p i from hi_eq] at hmul
      simpa [mul_one] using hmul
    have hrest := Finset.prod_eq_one_iff.mp (Nat.mul_left_cancel (hp i).pos hsplit)
    exact ⟨hi_eq, fun j hj ↦
      AddMonoid.addOrderOf_eq_one_iff.mp (hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))⟩
  · calc ∏ j : Fin k, addOrderOf ((x + y) j)
        = addOrderOf ((x + y) i) := Finset.prod_eq_single i
            (fun j _ hne ↦ by simp [Pi.add_apply, hj j hne])
            (fun h ↦ absurd (Finset.mem_univ i) h)
      _ = p i := hi

/-- Edge decomposition into `p i`-edges in `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))`. -/
theorem poeAddGraph_pi_prime_pow_adj_iff_isAddPEdge {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x y : ∀ i : Fin k, ZMod (p i ^ n i)) :
    (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Adj x y ↔ ∃ i, IsAddPEdge (p i) x y := by
  constructor
  · intro hadj
    rw [poeAddGraph_adj] at hadj
    rcases hadj with ⟨hne, hpr⟩
    have hprod := addOrderOf_pi_odd_prime_pow_eq_prod p n hp hpair (x + y)
    have hdvd_prod : addOrderOf (x + y) ∣ ∏ i : Fin k, addOrderOf ((x + y) i) := hprod ▸ dvd_rfl
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd_prod
    have hi_pow : addOrderOf (x + y) ∣ p i ^ n i := hi.trans (by
      simpa [Nat.card_zmod] using addOrderOf_dvd_natCard ((x + y) i))
    exact ⟨i, (isAddPEdge_iff _ _ _).mpr
      ⟨hne, ((hp i).eq_one_or_self_of_dvd _ (hpr.dvd_of_dvd_pow hi_pow)).resolve_left hpr.ne_one⟩⟩
  · rintro ⟨i, hi⟩; exact hi.adj (hp i)

/-- Adjacency characterization in `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))`. -/
theorem poeAddGraph_pi_prime_pow_adj_iff {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (x y : ∀ i : Fin k, ZMod (p i ^ n i)) :
    (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Adj x y ↔
      ∃ i, x ≠ y ∧ addOrderOf (x i + y i) = p i ∧ ∀ j ≠ i, x j + y j = 0 := by
  rw [poeAddGraph_pi_prime_pow_adj_iff_isAddPEdge p n hp hpair]
  exact exists_congr fun i ↦ poeAddGraph_pi_prime_pow_isAddPEdge_iff p n hp hpair i x y

end MultiFactorOrdersAndAdj

/-! ### 2. Zero Component $C^{(0)}$ and Disconnectedness -/

section ZeroComponentAndDisconnected

private def piPrimeSubgroupHom {p n : ℕ} (hn : 1 ≤ n) : ZMod p →+ ZMod (p ^ n) :=
  let c : ZMod (p ^ n) := ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  ZMod.lift p
    ⟨{ toFun := fun m : ℤ ↦ (m : ZMod (p ^ n)) * c
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      have h : ((p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel hn, ZMod.natCast_self]
      simpa [c] using h⟩

private lemma piPrimeSubgroupHom_injective {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Function.Injective (piPrimeSubgroupHom (p := p) hn) := by
  rw [piPrimeSubgroupHom, ZMod.lift_injective]
  intro m hm
  have hm' : ((m * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by simpa using hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at hm'
  have hpow : (p : ℤ) ^ n = (p : ℤ) ^ (n - 1) * p := by
    norm_cast; rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, mul_comm m] at hm'
  have hppos : (0 : ℤ) < (p : ℤ) ^ (n - 1) := by exact_mod_cast pow_pos hp.pos (n - 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr (Int.dvd_of_mul_dvd_mul_left hppos.ne' hm')

private lemma piPrime_nsmul_eq_zero_iff_exists {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (y : ZMod (p ^ n)) : p • y = 0 ↔ ∃ a : ZMod p, piPrimeSubgroupHom hn a = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ ?_⟩
  · have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hdvd : p ^ n ∣ p * y.val := (ZMod.natCast_eq_zero_iff (p * y.val) (p ^ n)).mp <| by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hy
    have hdvd2 : p * p ^ (n - 1) ∣ p * y.val := by rwa [← pow_succ', Nat.sub_add_cancel hn]
    obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd2
    refine ⟨(m : ZMod p), ?_⟩
    have hlift : piPrimeSubgroupHom hn ((m : ℤ) : ZMod p) =
        ((m : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
      rw [piPrimeSubgroupHom, ZMod.lift_coe]; rfl
    rw [show (m : ZMod p) = ((m : ℤ) : ZMod p) by simp, hlift]
    have hnat : ((m : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
        ((p ^ (n - 1) * m : ℕ) : ZMod (p ^ n)) := by push_cast; ring
    rw [hnat, ← hm, ZMod.natCast_zmod_val]
  · have ha : p • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
    rw [← map_nsmul, ha, map_zero]

private lemma poeAddGraph_pi_zmod_prime_connected {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    (poeAddGraph (∀ i : Fin k, ZMod (p i))).Connected := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i))
  have hreach_supp : ∀ (s : Finset (Fin k)) (y : ∀ i : Fin k, ZMod (p i)),
      (∀ i, y i ≠ 0 → i ∈ s) → G.Reachable 0 y := by
    classical
    intro s; induction s using Finset.induction with
    | empty =>
      intro y hy
      have hy0 : y = 0 := funext fun i ↦ by_contra fun h ↦ absurd (hy i h) (Finset.notMem_empty i)
      subst hy0; exact Reachable.refl 0
    | @insert i s his ih =>
      intro y hy
      by_cases hyi : y i = 0
      · exact ih y fun j hj ↦ (Finset.mem_insert.mp (hy j hj)).elim (fun h ↦ absurd (h ▸ hyi) hj) id
      · let y' : ∀ j : Fin k, ZMod (p j) := Function.update y i 0
        have hy'_supp : ∀ j, (-y') j ≠ 0 → j ∈ s := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp [y'] at hj
          · exact (Finset.mem_insert.mp (hy j fun h ↦ hj (by simp [y', hji, h]))).resolve_left hji
        have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun _ _ hab ↦
          (Nat.coprime_primes (hp _) (hp _)).mpr (hpair hab)
        have hadj : G.Adj (-y') y := by
          rw [poeAddGraph_adj]
          refine ⟨fun heq ↦ hyi ?_, ?_⟩
          · have hci := congrFun heq i; simp [y'] at hci; exact hci.symm
          · have hpi : p i • y i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
              (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (y i))
            have hord_i : addOrderOf (y i) = p i := ((hp i).eq_one_or_self_of_dvd _
              (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpi)).resolve_left fun h1 ↦
              hyi (AddMonoid.addOrderOf_eq_one_iff.mp h1)
            have hord_sum : addOrderOf (-y' + y) = p i := by
              rw [addOrderOf_pi_zmod_eq_prod p hcop (-y' + y),
                Finset.prod_eq_single i (fun j _ hji ↦ by simp [y', hji])
                  (fun h ↦ absurd (Finset.mem_univ i) h)]
              simpa [y'] using hord_i
            rw [hord_sum]; exact hp i
        exact (ih (-y') hy'_supp).trans (Adj.reachable hadj)
  exact ⟨fun u v ↦ (hreach_supp Finset.univ u (fun _ _ ↦ Finset.mem_univ _)).symm.trans
    (hreach_supp Finset.univ v (fun _ _ ↦ Finset.mem_univ _))⟩

/-- **Zero component $C^{(0)}$ (general-$k$ product form)**: in
`poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))` (`∀ i, 1 ≤ n i`), the connected component of `0`
has support `{u | ∀ i, p i • u i = 0}`, cardinality `∏ i, p i`, and is isomorphic to both
`poeAddGraph (∀ i, ZMod (p i))` and `poeAddGraph (ZMod (∏ i, p i))`. -/
theorem poeAddGraph_pi_prime_pow_zeroComponent {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hn : ∀ i, 1 ≤ n i) :
    ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk 0).supp =
        {u | ∀ i, p i • u i = 0} ∧
      Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk 0) =
        ∏ i : Fin k, p i ∧
      Nonempty (((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (∀ i : Fin k, ZMod (p i))) ∧
      Nonempty (((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (ZMod (∏ i : Fin k, p i))) := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))
  let S : Set (∀ i : Fin k, ZMod (p i ^ n i)) := {u | ∀ i, p i • u i = 0}
  have hclosed : ∀ ⦃u v : ∀ i : Fin k, ZMod (p i ^ n i)⦄, u ∈ S → G.Adj u v → v ∈ S := by
    rintro u v hu hadj j
    obtain ⟨i, _, hord, hzero⟩ := (poeAddGraph_pi_prime_pow_adj_iff p n hp hpair u v).mp hadj
    by_cases hji : j = i
    · subst hji
      have hpj : p j • (u j + v j) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord])
      rwa [nsmul_add, hu j, zero_add] at hpj
    · rw [eq_neg_of_add_eq_zero_right (hzero j hji), smul_neg, hu j, neg_zero]
  let φ : (∀ i : Fin k, ZMod (p i)) →+ (∀ i : Fin k, ZMod (p i ^ n i)) :=
    { toFun := fun a i ↦ piPrimeSubgroupHom (hn i) (a i)
      map_zero' := funext fun i ↦ map_zero _
      map_add' := fun a b ↦ funext fun i ↦ map_add _ (a i) (b i) }
  have hφ_inj : Function.Injective φ := fun _ _ hab ↦ funext fun i ↦
    piPrimeSubgroupHom_injective (hp i) (hn i) (congrFun hab i)
  have hφ_range : ∀ x : ∀ i : Fin k, ZMod (p i ^ n i), (∃ a, φ a = x) ↔ x ∈ S := fun x ↦
    ⟨fun ⟨a, ha⟩ i ↦ ha ▸ (piPrime_nsmul_eq_zero_iff_exists (hp i) (hn i) _).mpr ⟨a i, rfl⟩,
     fun hx ↦ by
       choose a ha using fun i ↦ (piPrime_nsmul_eq_zero_iff_exists (hp i) (hn i) (x i)).mp (hx i)
       exact ⟨a, funext ha⟩⟩
  let eInd : poeAddGraph (∀ i : Fin k, ZMod (p i)) ≃g G.induce S :=
    { toEquiv := Equiv.ofBijective (fun a ↦ ⟨φ a, (hφ_range (φ a)).mp ⟨a, rfl⟩⟩)
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ let ⟨a, ha⟩ := (hφ_range y).mpr hy; ⟨a, Subtype.ext ha⟩⟩
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (φ a) (φ b) ↔ (poeAddGraph (∀ i : Fin k, ZMod (p i))).Adj a b
        rw [poeAddGraph_adj, poeAddGraph_adj, hφ_inj.ne_iff, ← map_add,
          addOrderOf_injective φ hφ_inj (a + b)] }
  have hconn : (G.induce S).Connected :=
    { preconnected := fun a b ↦ by
        simpa using ((poeAddGraph_pi_zmod_prime_connected p hp hpair).preconnected
          (eInd.symm a) (eInd.symm b)).map eInd.toHom
      nonempty := ⟨⟨0, fun i ↦ smul_zero (p i)⟩⟩ }
  have hisoPi : (G.connectedComponentMk 0).toSimpleGraph ≃g
      poeAddGraph (∀ i : Fin k, ZMod (p i)) :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed (fun i ↦ smul_zero (p i))).trans
      eInd.symm
  have hcop : Pairwise (Function.onFun Nat.Coprime p) := fun _ _ hab ↦
    (Nat.coprime_primes (hp _) (hp _)).mpr (hpair hab)
  have hcard : Nat.card (G.connectedComponentMk 0) = ∏ i : Fin k, p i := by
    rw [Nat.card_congr hisoPi.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]; simp [ZMod.card]
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed (fun i ↦ smul_zero (p i)),
    hcard, ⟨hisoPi⟩, ⟨hisoPi.trans (poeAddGraphZModPiIso p hcop).symm⟩⟩

/-- Connectedness characterization for `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))`:
connected iff `∀ i, n i = 1`. -/
theorem poeAddGraph_pi_prime_pow_connected_iff {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hn : ∀ i, 1 ≤ n i) :
    (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Connected ↔ ∀ i, n i = 1 := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))
  have hzero := poeAddGraph_pi_prime_pow_zeroComponent p n hp hpair hn
  constructor
  · intro hconn i₀; by_contra hne
    have hge : 2 ≤ n i₀ := by have := hn i₀; omega
    have hmem : (Pi.single i₀ 1 : ∀ i : Fin k, ZMod (p i ^ n i)) ∈
        (G.connectedComponentMk 0).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (hconn 0 _).symm)
    rw [hzero.1] at hmem
    have hx0 : ((p i₀ : ℕ) : ZMod (p i₀ ^ n i₀)) = 0 := by simpa [nsmul_eq_mul] using hmem i₀
    have hle : p i₀ ^ n i₀ ≤ p i₀ :=
      Nat.le_of_dvd (hp i₀).pos ((ZMod.natCast_eq_zero_iff _ _).mp hx0)
    have hpow : p i₀ ^ 2 ≤ p i₀ ^ n i₀ := Nat.pow_le_pow_right (hp i₀).pos hge
    have hgt1 : 1 < p i₀ := (hp i₀).one_lt; nlinarith
  · intro hn1; refine ⟨fun x y ↦ ?_⟩
    have hp_all : ∀ z : ∀ i : Fin k, ZMod (p i ^ n i), ∀ i, p i • z i = 0 := fun z i ↦ by
      have hpow : (p i ^ n i) • z i = 0 := by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (z i)
      exact (congrArg (fun m : ℕ ↦ m • z i) (by rw [hn1 i, pow_one])).symm.trans hpow
    exact (G.connectedComponentMk 0).reachable_of_mem_supp (hzero.1 ▸ hp_all x) (hzero.1 ▸ hp_all y)

/-- Disconnectedness characterization for `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))`:
disconnected iff `∃ i, 2 ≤ n i`. -/
theorem poeAddGraph_pi_prime_pow_not_connected_iff {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hn : ∀ i, 1 ≤ n i) :
    ¬ (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Connected ↔ ∃ i, 2 ≤ n i := by
  rw [poeAddGraph_pi_prime_pow_connected_iff p n hp hpair hn]
  exact ⟨fun h ↦ by_contra fun hno ↦ h fun i ↦ by
      have := hn i; have : ¬ 2 ≤ n i := fun h2 ↦ hno ⟨i, h2⟩; omega,
    fun ⟨i, hi⟩ hall ↦ by have := hall i; omega⟩

end ZeroComponentAndDisconnected

/-! ### 3. Unified Two-Piece Coset Components Outside $C^{(0)}$ -/

section UnifiedHigherPiComponents

private lemma pi_odd_prime_two_nsmul_eq_zero_iff {p n : ℕ} (hp : p.Prime) (hp_gt : 2 < p)
    (y : ZMod (p ^ n)) : 2 • y = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
  obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow_coord hp y
  have hdvd : p ^ b ∣ 2 := hb ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hb)
  · have := Nat.le_of_dvd (by decide) ((dvd_pow_self p hpos.ne').trans hdvd); omega

private lemma pi_odd_prime_nsmul_two_nsmul_eq_zero_iff {p n : ℕ} (hp : p.Prime) (hp_gt : 2 < p)
    (y : ZMod (p ^ n)) : p • (2 • y) = 0 ↔ p • y = 0 := by
  rw [nsmul_left_comm]; exact pi_odd_prime_two_nsmul_eq_zero_iff hp hp_gt (p • y)

private lemma exists_pi_prime_torsion_ne_two {p n : ℕ} (hp : p.Prime) (hp_gt : 2 < p)
    (hn : 1 ≤ n) (a b : ZMod (p ^ n)) : ∃ v : ZMod (p ^ n), p • v = 0 ∧ v ≠ a ∧ v ≠ b := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Ω := Finset.univ.filter fun w : ZMod (p ^ n) ↦ p • w = 0
  have hΩ_card : Ω.card = p := by
    simpa [Ω] using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p) (n := n) (k := 1) hn
  have hle : ({a, b} : Finset (ZMod (p ^ n))).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (Ω \ {a, b}).card := by
    have := Finset.card_le_card_sdiff_add_card (s := Ω) (t := ({a, b} : Finset (ZMod (p ^ n))))
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact ⟨v, (Finset.mem_filter.mp hv.1).2, hv.2.1, hv.2.2⟩

/-- The two-piece coset support `(u + Ω) ∪ (-u + Ω)` generated by `u` in
`∀ i : Fin k, ZMod (p i ^ n i)`. -/
def piTwoPieceCosetSet {k : ℕ} {p n : Fin k → ℕ}
    (u : ∀ i : Fin k, ZMod (p i ^ n i)) : Set (∀ i : Fin k, ZMod (p i ^ n i)) :=
  {z | ∃ w : ∀ i : Fin k, ZMod (p i ^ n i), (∀ i, p i • w i = 0) ∧ (z = u + w ∨ z = -u + w)}

/-- Characterization of membership in `piTwoPieceCosetSet`. -/
@[simp, grind =]
theorem mem_piTwoPieceCosetSet {k : ℕ} {p n : Fin k → ℕ}
    (u z : ∀ i : Fin k, ZMod (p i ^ n i)) :
    z ∈ piTwoPieceCosetSet u ↔
      ∃ w : ∀ i : Fin k, ZMod (p i ^ n i), (∀ i, p i • w i = 0) ∧ (z = u + w ∨ z = -u + w) :=
  Iff.rfl

private lemma piTwoPieceCosetSet_ne {k : ℕ} {p n : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i)
    {u : ∀ i : Fin k, ZMod (p i ^ n i)} (hnot0 : ¬ (∀ i, p i • u i = 0))
    {w v : ∀ i : Fin k, ZMod (p i ^ n i)} (hw : ∀ i, p i • w i = 0) (hv : ∀ i, p i • v i = 0) :
    u + w ≠ -u + v := fun hz ↦ hnot0 fun i ↦
  (pi_odd_prime_nsmul_two_nsmul_eq_zero_iff (hp i) (hp2 i) (u i)).mp <| by
    have h2u : 2 • u = v - w := by
      rw [two_nsmul]; exact eq_sub_of_add_eq (by rw [add_assoc, hz]; abel)
    have h2ui : 2 • u i = v i - w i := congrFun h2u i
    rw [h2ui, smul_sub, hv i, hw i, sub_zero]

private lemma piTwoPieceCosetSet_closed_shift {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    {s w b : ∀ i : Fin k, ZMod (p i ^ n i)} (hw : ∀ i, p i • w i = 0)
    (hadj : (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Adj (s + w) b) :
    ∃ w' : ∀ i : Fin k, ZMod (p i ^ n i), (∀ i, p i • w' i = 0) ∧ b = -s + w' := by
  obtain ⟨i, _, hord, hzero⟩ := (poeAddGraph_pi_prime_pow_adj_iff p n hp hpair (s + w) b).mp hadj
  refine ⟨s + w + b - w, fun j ↦ ?_, by abel⟩
  have hpd : p j • ((s + w) j + b j) = 0 := by
    by_cases hji : j = i
    · subst hji; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord])
    · rw [hzero j hji, smul_zero]
  change p j • ((s + w) j + b j - w j) = 0; rw [smul_sub, hpd, hw j, sub_zero]

private lemma piTwoPieceCosetSet_closed {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (u : ∀ i : Fin k, ZMod (p i ^ n i)) :
    ∀ ⦃a b : ∀ i : Fin k, ZMod (p i ^ n i)⦄,
      a ∈ piTwoPieceCosetSet u →
      (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Adj a b →
      b ∈ piTwoPieceCosetSet u := by
  rintro a b ⟨w, hw, rfl | rfl⟩ hadj
  · obtain ⟨w', hw', hb⟩ := piTwoPieceCosetSet_closed_shift p n hp hpair hw hadj
    exact ⟨w', hw', Or.inr hb⟩
  · obtain ⟨w', hw', hb⟩ := piTwoPieceCosetSet_closed_shift p n hp hpair hw hadj
    exact ⟨w', hw', Or.inl (by rw [hb, neg_neg])⟩

private lemma piTwoPieceCosetSet_connected {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn : ∀ i, 1 ≤ n i) {u : ∀ i : Fin k, ZMod (p i ^ n i)}
    (hnot0 : ¬ (∀ i, p i • u i = 0)) :
    ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).induce (piTwoPieceCosetSet u)).Connected := by
  classical
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i)); let S := piTwoPieceCosetSet u
  have hmemP : ∀ w, (∀ i, p i • w i = 0) → u + w ∈ S := fun w hw ↦ ⟨w, hw, Or.inl rfl⟩
  have hmemM : ∀ v, (∀ i, p i • v i = 0) → -u + v ∈ S := fun v hv ↦ ⟨v, hv, Or.inr rfl⟩
  have hadj_pm : ∀ {w v : ∀ i : Fin k, ZMod (p i ^ n i)} (i : Fin k),
      (∀ j, p j • w j = 0) → (∀ j, p j • v j = 0) →
      w i + v i ≠ 0 → (∀ j ≠ i, w j + v j = 0) → G.Adj (u + w) (-u + v) := by
    intro w v i hw hv hne_i hzero_j
    rw [poeAddGraph_pi_prime_pow_adj_iff p n hp hpair]
    refine ⟨i, piTwoPieceCosetSet_ne hp hp2 hnot0 hw hv, ?_, fun j hj ↦ ?_⟩
    · have hsum : (u + w) i + (-u + v) i = w i + v i := by
        simp only [Pi.add_apply, Pi.neg_apply]; ring
      rw [hsum, addOrderOf_eq_prime_iff_zmod (hp i)]
      exact ⟨hne_i, by rw [smul_add, hw i, hv i, add_zero]⟩
    · have hsum : (u + w) j + (-u + v) j = w j + v j := by
        simp only [Pi.add_apply, Pi.neg_apply]; ring
      rw [hsum, hzero_j j hj]
  have hu_mem : u ∈ S := ⟨0, fun i ↦ smul_zero (p i), Or.inl (add_zero u).symm⟩
  have hreach_supp : ∀ (s : Finset (Fin k)) (w : ∀ i : Fin k, ZMod (p i ^ n i))
      (hw : ∀ i, p i • w i = 0), (∀ i, w i ≠ 0 → i ∈ s) →
      (G.induce S).Reachable ⟨u, hu_mem⟩ ⟨u + w, hmemP w hw⟩ := by
    intro s; induction s using Finset.induction with
    | empty =>
      intro w hw hsupp
      have hw0 : w = 0 := funext fun i ↦
        by_contra fun h ↦ absurd (hsupp i h) (Finset.notMem_empty i)
      subst hw0; simp
    | @insert i s his ih =>
      intro w hw hsupp
      by_cases hwi : w i = 0
      · exact ih w hw fun j hj ↦
          (Finset.mem_insert.mp (hsupp j hj)).elim (fun h ↦ absurd (h ▸ hwi) hj) id
      · let w' : ∀ j : Fin k, ZMod (p j ^ n j) := Function.update w i 0
        have hw' : ∀ j, p j • w' j = 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [w']
          · simp [w', hji, hw j]
        have hw'_supp : ∀ j, w' j ≠ 0 → j ∈ s := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; simp [w'] at hj
          · exact (Finset.mem_insert.mp
              (hsupp j fun h ↦ hj (by simp [w', hji, h]))).resolve_left hji
        obtain ⟨c, hc, hc0, hcw⟩ := exists_pi_prime_torsion_ne_two (hp i) (hp2 i) (hn i) 0 (-w i)
        let v : ∀ j : Fin k, ZMod (p j ^ n j) := Function.update (-w') i c
        have hv : ∀ j, p j • v j = 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [v, hc]
          · simp [v, hji, hw' j]
        have h1 : (G.induce S).Adj ⟨u + w', hmemP w' hw'⟩ ⟨-u + v, hmemM v hv⟩ :=
          hadj_pm i hw' hv (by simp [w', v, hc0]) (fun j hj ↦ by simp [v, hj])
        have h2 : (G.induce S).Adj ⟨-u + v, hmemM v hv⟩ ⟨u + w, hmemP w hw⟩ :=
          (hadj_pm i hw hv
            (by simp only [v, Function.update_self]; exact fun h ↦
              hcw (eq_neg_of_add_eq_zero_right h))
            (fun j hj ↦ by simp [v, w', hj])).symm
        exact ((ih w' hw' hw'_supp).trans (Adj.reachable h1)).trans (Adj.reachable h2)
  have hreach_all : ∀ z (hz : z ∈ S), (G.induce S).Reachable ⟨u, hu_mem⟩ ⟨z, hz⟩ := by
    rintro z ⟨w, hw, rfl | rfl⟩
    · exact hreach_supp Finset.univ w hw (fun _ _ ↦ Finset.mem_univ _)
    · obtain ⟨i₀, _⟩ : ∃ i₀ : Fin k, p i₀ • u i₀ ≠ 0 :=
        by_contra fun hno ↦ hnot0 fun i ↦ by_contra fun hi ↦ hno ⟨i, hi⟩
      obtain ⟨e, he, he0, _⟩ := exists_pi_prime_torsion_ne_two (hp i₀) (hp2 i₀) (hn i₀) 0 0
      let w' : ∀ j : Fin k, ZMod (p j ^ n j) := Function.update (-w) i₀ (e - w i₀)
      have hw' : ∀ j, p j • w' j = 0 := fun j ↦ by
        by_cases hji : j = i₀
        · subst hji; simp [w', smul_sub, he, hw j]
        · simp [w', hji, hw j]
      have hadj : (G.induce S).Adj ⟨u + w', hmemP w' hw'⟩ ⟨-u + w, hmemM w hw⟩ :=
        hadj_pm i₀ hw' hw (by simp [w', he0]) (fun j hj ↦ by simp [w', hj])
      exact (hreach_supp Finset.univ w' hw' (fun _ _ ↦ Finset.mem_univ _)).trans
        (Adj.reachable hadj)
  exact { preconnected := fun a b ↦ (hreach_all a.1 a.2).symm.trans (hreach_all b.1 b.2)
          nonempty := ⟨⟨u, hu_mem⟩⟩ }

private lemma piTwoPieceCosetSet_card {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hn : ∀ i, 1 ≤ n i)
    {u : ∀ i : Fin k, ZMod (p i ^ n i)} (hnot0 : ¬ (∀ i, p i • u i = 0)) :
    Nat.card {z // z ∈ piTwoPieceCosetSet u} = 2 * ∏ i : Fin k, p i := by
  classical
  have : ∀ i : Fin k, NeZero (p i ^ n i) := fun i ↦ ⟨pow_ne_zero (n i) (hp i).ne_zero⟩
  let Ω := {w : ∀ i : Fin k, ZMod (p i ^ n i) // ∀ i, p i • w i = 0}
  have hΩ_card : Nat.card Ω = ∏ i : Fin k, p i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpi :
        (Finset.univ.filter fun w : ∀ i : Fin k, ZMod (p i ^ n i) ↦ ∀ i, p i • w i = 0) =
          Fintype.piFinset fun i : Fin k ↦
            Finset.univ.filter fun a : ZMod (p i ^ n i) ↦ p i • a = 0 := by
      ext w; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : Fact (p i).Prime := ⟨hp i⟩
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p i) (n := n i) (k := 1) (hn i)
  let f : Ω ⊕ Ω → {z // z ∈ piTwoPieceCosetSet u} := fun
    | .inl w => ⟨u + w.1, w.1, w.2, Or.inl rfl⟩
    | .inr w => ⟨-u + w.1, w.1, w.2, Or.inr rfl⟩
  have hf_bij : Function.Bijective f := ⟨by
    rintro (⟨w₁, hw₁⟩ | ⟨w₁, hw₁⟩) (⟨w₂, hw₂⟩ | ⟨w₂, hw₂⟩) h
    · exact congrArg Sum.inl (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    · exact absurd (congrArg Subtype.val h) (piTwoPieceCosetSet_ne hp hp2 hnot0 hw₁ hw₂)
    · exact absurd (congrArg Subtype.val h).symm (piTwoPieceCosetSet_ne hp hp2 hnot0 hw₂ hw₁)
    · exact congrArg Sum.inr (Subtype.ext (add_left_cancel (congrArg Subtype.val h))),
    by rintro ⟨z, w, hw, rfl | rfl⟩; exacts [⟨.inl ⟨w, hw⟩, rfl⟩, ⟨.inr ⟨w, hw⟩, rfl⟩]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sum, hΩ_card, ← two_mul]

private lemma sum_sub_one_eq_sum_sub_card {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ∑ i : Fin k, (p i - 1) = (∑ i : Fin k, p i) - k := by
  have hsum : ∑ i : Fin k, (p i - 1) + k = ∑ i : Fin k, p i := by
    calc ∑ i : Fin k, (p i - 1) + k
        = ∑ i : Fin k, (p i - 1) + ∑ _i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ((p i - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin k, p i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hp i)
  omega

/-- Every vertex `u` outside the zero component (`¬ (∀ i, p i • u i = 0)`) has exact degree
`∑ i, (p i - 1) = (∑ i, p i) - k` in `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))`. -/
theorem poeAddGraph_pi_prime_pow_degree_eq {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (hn : ∀ i, 1 ≤ n i) {u : ∀ i : Fin k, ZMod (p i ^ n i)}
    (hnot0 : ¬ (∀ i, p i • u i = 0)) :
    (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).degree u = ∑ i : Fin k, (p i - 1) ∧
      (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).degree u = (∑ i : Fin k, p i) - k := by
  classical
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))
  let W : ∀ i : Fin k, Finset (ZMod (p i ^ n i)) := fun i ↦
    Finset.univ.filter fun w ↦ addOrderOf w = p i
  have hW_card : ∀ i, (W i).card = p i - 1 := fun i ↦ by
    have hdvd : p i ∣ p i ^ n i := by simpa using Nat.pow_dvd_pow (p i) (hn i)
    dsimp [W]; rw [card_filter_addOrderOf_zmod_eq_totient hdvd, Nat.totient_prime (hp i)]
  let nbr : (Σ i : Fin k, W i) → (∀ j : Fin k, ZMod (p j ^ n j)) := fun ⟨i, w⟩ ↦
    Function.update (-u) i (w.1 - u i)
  have hnbr_adj : ∀ s : Σ i : Fin k, W i, G.Adj u (nbr s) := fun ⟨i, w, hw⟩ ↦ by
    have hw_ord : addOrderOf w = p i := (Finset.mem_filter.mp hw).2
    have hne : u ≠ nbr ⟨i, w, hw⟩ := fun heq ↦ hnot0 fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hcj := congrFun heq j; simp only [nbr, Function.update_self] at hcj
        have h2u : 2 • u j = w := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp hcj
        exact (pi_odd_prime_nsmul_two_nsmul_eq_zero_iff (hp j) (hp2 j) (u j)).mp
          (by rw [h2u]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw_ord]))
      · have hcj := congrFun heq j; simp only [nbr, Function.update_of_ne hji, Pi.neg_apply] at hcj
        have h2u : 2 • u j = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp hcj
        rw [(pi_odd_prime_two_nsmul_eq_zero_iff (hp j) (hp2 j) (u j)).mp h2u, smul_zero]
    rw [poeAddGraph_pi_prime_pow_adj_iff p n hp hpair]
    refine ⟨i, hne, ?_, fun j hj ↦ ?_⟩
    · simp only [nbr, Function.update_self, add_sub_cancel]; exact hw_ord
    · simp only [nbr, Function.update_of_ne hj, Pi.neg_apply, add_neg_cancel]
  have hnbr_inj : Function.Injective nbr := by
    rintro ⟨i₁, w₁, hw₁⟩ ⟨i₂, w₂, hw₂⟩ heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hval := congrFun heq i₁; simp only [nbr, Function.update_self] at hval
      exact congrArg (Sigma.mk i₁) (Subtype.ext (sub_left_inj.mp hval))
    · have hval := congrFun heq i₁
      simp only [nbr, Function.update_self, Function.update_of_ne hi, Pi.neg_apply] at hval
      have hw1_0 : w₁ = 0 := add_right_cancel (by rwa [← sub_eq_add_neg, zero_add])
      have hw1_ord : addOrderOf w₁ = p i₁ := (Finset.mem_filter.mp hw₁).2
      rw [hw1_0, addOrderOf_zero] at hw1_ord; exact False.elim ((hp i₁).ne_one hw1_ord.symm)
  have hnbr_set : G.neighborFinset u = Finset.univ.image nbr := by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    refine ⟨fun hadj ↦ ?_, fun ⟨s, _, hs⟩ ↦ hs ▸ hnbr_adj s⟩
    obtain ⟨i, _, hord, hzero⟩ := (poeAddGraph_pi_prime_pow_adj_iff p n hp hpair u v).mp hadj
    refine ⟨⟨i, u i + v i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩⟩, Finset.mem_univ _,
      funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [nbr]
    · simp [nbr, hji, eq_neg_of_add_eq_zero_right (hzero j hji)]
  have hdeg1 : G.degree u = ∑ i : Fin k, (p i - 1) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_set,
      Finset.card_image_of_injective _ hnbr_inj, Finset.card_univ, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_coe, hW_card i]
  exact ⟨hdeg1, hdeg1.trans (sum_sub_one_eq_sum_sub_card p fun i ↦ (hp2 i).le.trans' (by decide))⟩

/-- **Unified higher-component theorem (general-$k$)**: for pairwise distinct odd primes `p`,
`∀ i, 1 ≤ n i`, every vertex `u` outside $C^{(0)}$ (`¬ (∀ i, p i • u i = 0)`) generates a
connected component in `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))` with support
`piTwoPieceCosetSet u`, cardinality `2 * ∏ i, p i`, uniform degree `(∑ i, p i) - k`, and
`((∑ i, p i) - k)`-regular induced subgraph. -/
theorem poeAddGraph_pi_prime_pow_higher_component {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (hn : ∀ i, 1 ≤ n i) {u : ∀ i : Fin k, ZMod (p i ^ n i)}
    (hnot0 : ¬ (∀ i, p i • u i = 0)) :
    ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u).supp =
        piTwoPieceCosetSet u ∧
      Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u) =
        2 * ∏ i : Fin k, p i ∧
      (∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u).supp,
        (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).degree y = (∑ i : Fin k, p i) - k) ∧
      ∀ [((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk
          u).toSimpleGraph.LocallyFinite],
        ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk
          u).toSimpleGraph.IsRegularOfDegree ((∑ i : Fin k, p i) - k) := by
  classical
  have hu_mem : u ∈ piTwoPieceCosetSet u := ⟨0, fun i ↦ smul_zero (p i), Or.inl (add_zero u).symm⟩
  have hsupp : ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u).supp =
      piTwoPieceCosetSet u :=
    connectedComponent_supp_eq_of_closed
      (piTwoPieceCosetSet_connected p n hp hp2 hpair hn hnot0)
      (piTwoPieceCosetSet_closed p n hp hpair u) hu_mem
  have hcard : Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u) =
      2 * ∏ i : Fin k, p i := by
    change Nat.card {z // z ∈ ((poeAddGraph
      (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u).supp} = 2 * ∏ i : Fin k, p i
    rw [hsupp]; exact piTwoPieceCosetSet_card p n hp hp2 hn hnot0
  have hdeg : ∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk u).supp,
      (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).degree y = (∑ i : Fin k, p i) - k := by
    intro y hy
    have hnot0y : ¬ (∀ i, p i • y i = 0) := fun hy0 ↦ by
      rw [hsupp] at hy
      rcases hy with ⟨w, hw, rfl | rfl⟩
      · exact hnot0 fun i ↦ by simpa [hw i] using hy0 i
      · exact hnot0 fun i ↦ by simpa [hw i] using hy0 i
    exact (poeAddGraph_pi_prime_pow_degree_eq p n hp hp2 hpair hn hnot0y).2
  refine ⟨hsupp, hcard, hdeg, fun v ↦ ?_⟩
  rw [degree_connectedComponent_toSimpleGraph _ v]; exact hdeg v.1 v.2

end UnifiedHigherPiComponents

/-! ### 4. Section 8 General-$k$ Structure Theorems (Product and Cyclic CRT Forms) -/

section GeneralStructureTheorems

private lemma prod_odd_prime_pow_sub_prod_eq {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hn : ∀ i, 1 ≤ n i) :
    (∏ i : Fin k, p i ^ n i) - (∏ i : Fin k, p i) =
      (2 * ∏ i : Fin k, p i) * (((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2) := by
  let P := ∏ i : Fin k, p i; let M := ∏ i : Fin k, p i ^ (n i - 1)
  have hprod : ∏ i : Fin k, p i ^ n i = P * M := by
    calc ∏ i : Fin k, p i ^ n i
        = ∏ i : Fin k, (p i * p i ^ (n i - 1)) := Finset.prod_congr rfl fun i _ ↦ by
          rw [← pow_succ', Nat.sub_add_cancel (hn i)]
      _ = P * M := Finset.prod_mul_distrib
  have hodd_M : Odd M := Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one
    fun i _ ↦ ((hp i).odd_of_ne_two (hp2 i).ne').pow
  obtain ⟨m, hm⟩ := hodd_M
  have hM1 : M - 1 = 2 * m := by omega
  have hdiv : (M - 1) / 2 = m := by rw [hM1, Nat.mul_div_cancel_left _ (by decide)]
  change (∏ i : Fin k, p i ^ n i) - P = (2 * P) * ((M - 1) / 2)
  rw [hprod, ← Nat.mul_sub_one, hdiv, hM1]; ring

/-- **Section 8 General-$k$ Structure Theorem (product form, all `1 ≤ n i`)**
(`POE_GROUP_WISE.tex`, lines 101 and 2222–2228): for pairwise distinct odd primes `p` and
`∀ i, 1 ≤ n i`, `poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))` is connected iff `∀ i, n i = 1`
and decomposes into the `∏ i, p i`-vertex `0`-component isomorphic to
`poeAddGraph (ZMod (∏ i, p i))` together with `((∏ i, p i ^ (n i - 1)) - 1) / 2` regular
components of cardinality `2 * ∏ i, p i` and degree `(∑ i, p i) - k` (repairing Erratum 5). -/
theorem poeAddGraph_pi_odd_prime_pow_structure {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (hn : ∀ i, 1 ≤ n i) :
    ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Connected ↔ ∀ i, n i = 1) ∧
      (Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk 0) =
          ∏ i : Fin k, p i ∧
        Nonempty (((poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk
          0).toSimpleGraph ≃g poeAddGraph (ZMod (∏ i : Fin k, p i)))) ∧
      Nat.card {c : (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).ConnectedComponent //
          c ≠ (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk 0} =
        ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 ∧
      (∀ c : (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).ConnectedComponent,
        c ≠ (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).connectedComponentMk 0 →
          Nat.card c = 2 * ∏ i : Fin k, p i ∧
            (∀ y ∈ c.supp,
              (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).degree y = (∑ i : Fin k, p i) - k) ∧
            ∀ [c.toSimpleGraph.LocallyFinite],
              c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin k, p i) - k)) ∧
      Nat.card (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).ConnectedComponent =
        ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 + 1 := by
  classical
  let G := poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))
  let c₀ := G.connectedComponentMk 0
  let P : (∀ i : Fin k, ZMod (p i ^ n i)) → Prop := fun u ↦ ¬ (∀ i, p i • u i = 0)
  have hzero := poeAddGraph_pi_prime_pow_zeroComponent p n hp hpair hn
  have hP_closed : ∀ u, P u → ∀ v, G.Adj u v → P v := fun u hu v hadj hv ↦ by
    have huv : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable hadj)
    have hu_mem : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
      (huv.trans ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hv)))
    rw [hzero.1] at hu_mem; exact hu hu_mem
  have hP_comp : ∀ u, P u → Nat.card (G.connectedComponentMk u) = 2 * ∏ i : Fin k, p i ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = (∑ i : Fin k, p i) - k) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree ((∑ i : Fin k, p i) - k) :=
    fun u hu ↦ (poeAddGraph_pi_prime_pow_higher_component p n hp hp2 hpair hn hu).2
  have hm_pos : 0 < 2 * ∏ i : Fin k, p i :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun i _ ↦ (hp i).pos)
  have hcount := ncard_components_of_pred_uniform_card P (2 * ∏ i : Fin k, p i) hm_pos
    hP_closed (fun u hu ↦ (hP_comp u hu).1)
  have hnotP_card : (Finset.univ.filter fun u : ∀ i : Fin k, ZMod (p i ^ n i) ↦ ¬ P u).card =
      ∏ i : Fin k, p i := by
    have heq : (Finset.univ.filter fun u : ∀ i : Fin k, ZMod (p i ^ n i) ↦ ¬ P u) =
        Finset.univ.filter fun u ↦ u ∈ c₀.supp := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_not]; rw [hzero.1]; rfl
    rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hzero.2.1
  have hP_card : (Finset.univ.filter P).card = (∏ i : Fin k, p i ^ n i) - (∏ i : Fin k, p i) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (∀ i : Fin k, ZMod (p i ^ n i)))) P
    rw [hnotP_card, Finset.card_univ, Fintype.card_pi] at hsplit
    simp only [ZMod.card] at hsplit; omega
  have hbij : {c : G.ConnectedComponent // c ≠ c₀} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc0⟩ ↦ ⟨c, by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ⟨u, fun hu0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hu0)), rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, fun heq ↦ by
        obtain ⟨u, hu, hcu⟩ := hc
        have hmem : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (hcu.trans heq)
        rw [hzero.1] at hmem; exact hu hmem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hne0_card : Nat.card {c : G.ConnectedComponent // c ≠ c₀} =
      ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 := by
    rw [Nat.card_congr hbij, hcount.2, hP_card,
      prod_odd_prime_pow_sub_prod_eq p n hp hp2 hn, Nat.mul_div_cancel_left _ hm_pos]
  have hne0_props : ∀ c : G.ConnectedComponent, c ≠ c₀ →
      Nat.card c = 2 * ∏ i : Fin k, p i ∧
        (∀ y ∈ c.supp, G.degree y = (∑ i : Fin k, p i) - k) ∧
        ∀ [c.toSimpleGraph.LocallyFinite],
          c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin k, p i) - k) := by
    intro c hc0; obtain ⟨u, rfl⟩ := c.exists_rep
    exact hP_comp u (fun hu0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hu0)))
  have htotal : Nat.card G.ConnectedComponent = ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsplit := Finset.card_erase_add_one (Finset.mem_univ c₀)
    have hsub : (Finset.univ.erase c₀).card = Nat.card {c : G.ConnectedComponent // c ≠ c₀} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c; simp
    rw [Finset.card_univ] at hsplit; rw [← hsplit, hsub, hne0_card]
  exact ⟨poeAddGraph_pi_prime_pow_connected_iff p n hp hpair hn, ⟨hzero.2.1, hzero.2.2.2⟩,
    hne0_card, hne0_props, htotal⟩

/-- **Section 8 General-$k$ Structure Theorem (cyclic CRT form, all `1 ≤ n i`)**
(`POE_GROUP_WISE.tex`, lines 101 and 2222–2228): full component decomposition of
`poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))` transferred across `poeAddGraphZModPiIso`
(repairing Erratum 5). -/
theorem poeAddGraph_prod_odd_prime_pow_structure {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [NeZero (∏ i : Fin k, p i ^ n i)] (hn : ∀ i, 1 ≤ n i) :
    ((poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).Connected ↔ ∀ i, n i = 1) ∧
      (Nat.card ((poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).connectedComponentMk 0) =
          ∏ i : Fin k, p i ∧
        Nonempty (((poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).connectedComponentMk
          0).toSimpleGraph ≃g poeAddGraph (ZMod (∏ i : Fin k, p i)))) ∧
      Nat.card {c : (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).ConnectedComponent //
          c ≠ (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).connectedComponentMk 0} =
        ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 ∧
      (∀ c : (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).ConnectedComponent,
        c ≠ (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).connectedComponentMk 0 →
          Nat.card c = 2 * ∏ i : Fin k, p i ∧
            (∀ y ∈ c.supp,
              (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).degree y = (∑ i : Fin k, p i) - k) ∧
            ∀ [c.toSimpleGraph.LocallyFinite],
              c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin k, p i) - k)) ∧
      Nat.card (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).ConnectedComponent =
        ((∏ i : Fin k, p i ^ (n i - 1)) - 1) / 2 + 1 := by
  classical
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  have hcop := pairwise_coprime_prime_pow p n hp hpair
  have hst := poeAddGraph_pi_odd_prime_pow_structure p n hp hp2 hpair hn
  have ht := poeAddGraph_component_structure_transfer
    (poeAddGraphZModPiIso (fun i ↦ p i ^ n i) hcop)
    (poeAddGraphZModPiIso_zero (fun i ↦ p i ^ n i) hcop)
    hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2
  exact ⟨ht.1.trans hst.1, ht.2⟩

/-- **Section 8 General-$k$ Disconnectedness (cyclic CRT form, `∃ i, 2 ≤ n i`)**:
`poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))` is disconnected whenever `∃ i, 2 ≤ n i`. -/
theorem poeAddGraph_prod_odd_prime_pow_not_connected_iff {k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) (hn : ∀ i, 1 ≤ n i) :
    ¬ (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).Connected ↔ ∃ i, 2 ≤ n i := by
  have hcop := pairwise_coprime_prime_pow p n hp hpair
  let e := poeAddGraphZModPiIso (fun i ↦ p i ^ n i) hcop
  have heq : (poeAddGraph (ZMod (∏ i : Fin k, p i ^ n i))).Connected ↔
      (poeAddGraph (∀ i : Fin k, ZMod (p i ^ n i))).Connected :=
    ⟨fun hc ↦ ⟨fun x y ↦ by simpa using (hc.preconnected (e.symm x) (e.symm y)).map e.toHom⟩,
     fun hc ↦ ⟨fun x y ↦ by simpa using (hc.preconnected (e x) (e y)).map e.symm.toHom⟩⟩
  rw [heq, poeAddGraph_pi_prime_pow_not_connected_iff p n hp hpair hn]

end GeneralStructureTheorems

end Papers.arxiv_2603_19669
