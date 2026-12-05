module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38640.SpecificTwoGroups
public import PaperLib.GroupTheory.ExteriorPower.AbelianSchurMultiplier
public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import TauCeti.Algebra.Group.Primary.Decomposition

/-!
# Section 4: P-Groups and Simple Cases of the Transfer Kernel Bound

Formalization of Section 4 ("Simple Cases") of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):

* Finite abelian $2$-group helpers (`exists_antitone_twoPow_decomp`,
  `natCard_sq_eq_one_pi_multiplicative_two_pow`,
  `natCard_schurMultiplier_pi_multiplicative_two_pow`).
* Abelian transfer kernel bound $|\ker(\mathrm{Ver}_H)| \le 2 |M(G)|$ and equality condition
  (`prop1_abelian_twoGroup_bound`, `prop1_abelian_twoGroup_eq_iff`).
* $P$-groups (`IsPTypeGroup`), centrality of order-$2$ normal subgroups
  (`normal_le_center_of_card_eq_two`), and quotient stability (`lemma_cor_a`, `lemma_cor_b`).
* Classification of $P$-groups: $G \simeq* Q_8$ or $M_{2^n}$ ($n \ge 4$) (`theorem_main`).
* Transfer kernel bound for $|[G, G]| = 2$ (`prop2_commutator_card_two_bound`).

## Source correspondence (`transfer_final.tex`, lines 306–443)

* Proposition 3 (`lines 310–324`): `prop1_abelian_twoGroup_bound`, `prop1_abelian_twoGroup_eq_iff`.
* Proposition 4 (`lines 330–361`): `prop2_commutator_card_two_bound`.
* $P$-group definition (`lines 363–366`): `IsPTypeGroup`, `normal_le_center_of_card_eq_two`,
  `IsPTypeGroup.of_mulEquiv`.
* Lemma 5 (`lines 368–384`): `lemma_cor_a`, `lemma_cor_b`.
* Theorem 6 (`lines 387–442`): `theorem_main`.
-/

public section

namespace Papers.arxiv_2610_38640

open Subgroup
open scoped commutatorElement

universe u v

/-! ## 1. Finite Abelian 2-Group Decomposition Helpers -/

section AbelianTwoGroups

private lemma abelianization_of_surjective (G : Type*) [Group G] :
    Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
      QuotientGroup.mk_surjective

private lemma not_isMulCommutative_of_natCard_commutator_eq_two {G : Type*} [Group G]
    (h : Nat.card (commutator G) = 2) : ¬ IsMulCommutative G := fun _ ↦ by
  rw [commutator_eq_bot G, Subgroup.card_bot] at h; omega

private lemma nontrivial_of_index_eq_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) : Nontrivial G := by_contra fun h ↦ by
  rw [not_nontrivial_iff_subsingleton] at h; rw [Subsingleton.elim H ⊤, Subgroup.index_top] at hH
  omega

private lemma natCard_quotient_mul {G : Type*} [Group G] (N : Subgroup G) :
    Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by rw [← N.index_eq_card, N.card_mul_index]

private lemma natCard_sq_eq_one_multiplicative_zmod_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {z : Multiplicative (ZMod (2 ^ k)) // z ^ 2 = 1} = 2 := by
  classical
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have _ : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let w : ZMod (2 ^ k) := (2 ^ (k - 1) : ℕ)
  have hw0 : w ≠ 0 := fun h ↦ by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (pow_pos (by decide)
      (k - 1)) ((ZMod.natCast_eq_zero_iff _ _).mp h))
    omega
  have h2w : (2 : ZMod (2 ^ k)) * w = 0 := by rw [show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k))
    from rfl, show w = (2 ^ (k - 1) : ℕ) from rfl, ← Nat.cast_mul, ← hpow, ZMod.natCast_self]
  have hiff (x : ZMod (2 ^ k)) : 2 * x = 0 ↔ x = 0 ∨ x = w := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun hw ↦ hw ▸ h2w)⟩
    obtain ⟨q, hq⟩ : 2 ^ (k - 1) ∣ x.val := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp <|
      by rw [← hpow, ← ZMod.natCast_eq_zero_iff]; push_cast; simpa using h
    have hq2 : q < 2 := by have := x.val_lt; rw [hq, hpow] at this; nlinarith
    interval_cases q
    · exact Or.inl ((ZMod.val_eq_zero x).mp (by simpa using hq))
    · exact Or.inr (by rw [← ZMod.natCast_zmod_val x, hq, mul_one])
  let e : Bool ≃ {z : Multiplicative (ZMod (2 ^ k)) // z ^ 2 = 1} :=
    ⟨fun b ↦ ⟨Multiplicative.ofAdd (if b then w else 0), Multiplicative.toAdd.injective
        (by cases b <;> simp [toAdd_pow, nsmul_eq_mul, h2w])⟩,
      fun z ↦ decide (Multiplicative.toAdd z.1 = w), fun b ↦ by cases b <;> simp [hw0.symm],
      fun z ↦ Subtype.ext (Multiplicative.toAdd.injective <| by rcases (hiff _).mp (by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd z.2) with h | h <;>
          simp [h, hw0.symm])⟩
  rw [← Nat.card_congr e]; simp

/-- Number of elements $x$ with $x^2 = 1$ in $\prod_{i : \mathrm{Fin}\, r}
\mathbb{Z}/2^{a_i}\mathbb{Z}$ when $a_i \ge 1$ for all $i$. -/
theorem natCard_sq_eq_one_pi_multiplicative_two_pow {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 1 ≤ a i) :
    Nat.card {x : ∀ i : Fin r, Multiplicative (ZMod (2 ^ a i)) // x ^ 2 = 1} = 2 ^ r := by
  let e : {x : ∀ i : Fin r, Multiplicative (ZMod (2 ^ a i)) // x ^ 2 = 1} ≃
      ∀ i : Fin r, {z : Multiplicative (ZMod (2 ^ a i)) // z ^ 2 = 1} :=
    ⟨fun x i ↦ ⟨x.1 i, by simpa using congrFun x.2 i⟩,
      fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [natCard_sq_eq_one_multiplicative_zmod_two_pow (ha _), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Transport of $|\{x : A \mid x^2 = 1\}|$ along a group isomorphism $A \simeq^* B$. -/
theorem natCard_sq_eq_one_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    Nat.card {x : A // x ^ 2 = 1} = Nat.card {y : B // y ^ 2 = 1} :=
  Nat.card_congr ⟨fun x ↦ ⟨e x.1, by rw [← map_pow, x.2, map_one]⟩,
    fun y ↦ ⟨e.symm y.1, by rw [← map_pow, y.2, map_one]⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩

/-- Exact cardinality of the Schur multiplier of $\prod_{i : \mathrm{Fin}\, r}
\mathbb{Z}/2^{a_i}\mathbb{Z}$: $|M(\prod_i C_{2^{a_i}})| = 2^{\sum_{i < j} \min(a_i, a_j)}$. -/
theorem natCard_schurMultiplier_pi_multiplicative_two_pow {r : ℕ} (a : Fin r → ℕ) :
    Nat.card (Group.SchurMultiplier (∀ i : Fin r, Multiplicative (ZMod (2 ^ a i)))) =
      2 ^ (∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (a p.1.1) (a p.1.2)) := by
  have hgcd (i j : Fin r) : Nat.gcd (2 ^ a i) (2 ^ a j) = 2 ^ min (a i) (a j) := by
    rcases le_total (a i) (a j) with h | h <;>
      [rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 h)];
        rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 h)]]
  have _ : ∀ p : {p : Fin r × Fin r // p.1 < p.2},
      NeZero (Nat.gcd (2 ^ a p.1.1) (2 ^ a p.1.2)) := fun p ↦ ⟨by rw [hgcd]; positivity⟩
  rw [Nat.card_congr (schurMultiplier_pi_multiplicative_zmod (fun i ↦ 2 ^ a i)).toEquiv,
    Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.card_zmod, hgcd]

/-- Transport of $|M(A)|$ along a group isomorphism $A \simeq^* B$. -/
theorem natCard_schurMultiplier_of_mulEquiv {A : Type u} {B : Type v} [Group A] [Group B]
    (e : A ≃* B) : Nat.card (Group.SchurMultiplier A) = Nat.card (Group.SchurMultiplier B) :=
  Nat.card_congr (Group.SchurMultiplier.congr e).toEquiv

/-- Structure and invariants of a nontrivial finite commutative $2$-group $A$: there exist
$r \ge 1$ and an antitone positive tuple $a : \mathrm{Fin}\, r \to \mathbb{N}$ such that
$A \simeq^* \prod_{i : \mathrm{Fin}\, r} \mathrm{Multiplicative}(\mathbb{Z}/2^{a_i}\mathbb{Z})$,
$|A[2]| = 2^r$, and $|M(A)| = 2^{\sum_{i < j} \min(a_i, a_j)}$. -/
theorem exists_antitone_twoPow_decomp {A : Type u} [Group A] [Finite A] [IsMulCommutative A]
    [Nontrivial A] (hA : IsPGroup 2 A) :
    ∃ (r : ℕ) (a : Fin r → ℕ),
      1 ≤ r ∧ (∀ i, 1 ≤ a i) ∧ Antitone a ∧
        Nonempty (A ≃* ∀ i : Fin r, Multiplicative (ZMod (2 ^ a i))) ∧
        Nat.card {x : A // x ^ 2 = 1} = 2 ^ r ∧
        Nat.card (Group.SchurMultiplier A) =
          2 ^ (∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (a p.1.1) (a p.1.2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CommGroup A := { ‹Group A› with mul_comm := mul_comm' }
  let r := Group.rank A; let a := hA.abelianExponents; have hpos := hA.one_le_abelianExponents
  obtain ⟨e⟩ := hA.nonempty_mulEquiv_pi_abelianExponents
  refine ⟨r, a, Group.rank_pos A, hpos, hA.antitone_abelianExponents, ⟨e⟩, ?_, ?_⟩
  · rw [natCard_sq_eq_one_of_mulEquiv e, natCard_sq_eq_one_pi_multiplicative_two_pow hpos]
  · rw [natCard_schurMultiplier_of_mulEquiv e, natCard_schurMultiplier_pi_multiplicative_two_pow]

end AbelianTwoGroups

/-! ## 2. Abelian Transfer Kernel Bound and Equality Characterization -/

section PropOne

private lemma tri_le_sum_min {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i) :
    r * (r - 1) / 2 ≤ ∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (a p.1.1) (a p.1.2) := by
  let e : {p : Fin r × Fin r // p.1 < p.2} ≃ Σ j : Fin r, Fin j.1 :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩, fun s ↦ ⟨(⟨s.2.1, Nat.lt_trans s.2.2 s.1.2⟩, s.1), s.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : Fintype.card {p : Fin r × Fin r // p.1 < p.2} = r * (r - 1) / 2 := by
    rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
    simpa using (Fin.sum_univ_eq_sum_range id r).trans (Finset.sum_range_id r)
  exact (by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] :
      r * (r - 1) / 2 = ∑ _p : {p : Fin r × Fin r // p.1 < p.2}, 1) ▸
    Finset.sum_le_sum fun p _ ↦ le_min (ha p.1.1) (ha p.1.2)

private lemma rank_le_tri_of_three_le {r : ℕ} (hr : 3 ≤ r) : r ≤ r * (r - 1) / 2 :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left r (by omega : 2 ≤ r - 1))

private lemma fin_two_pair_univ {r : ℕ} (hr : r = 2) :
    (Finset.univ : Finset {p : Fin r × Fin r // p.1 < p.2}) =
      {⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩} := by
  subst hr; ext ⟨⟨i, j⟩, hij⟩; simp only [Finset.mem_univ, Finset.mem_singleton,
    Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, true_iff]
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma sum_min_fin_two {r : ℕ} (hr : r = 2) {a : Fin r → ℕ} (hanti : Antitone a) :
    ∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (a p.1.1) (a p.1.2) = a ⟨1, by omega⟩ := by
  rw [fin_two_pair_univ hr, Finset.sum_singleton]
  exact min_eq_right (hanti (Fin.mk_le_mk.mpr (Nat.zero_le 1)))

private def mulEquiv_fin_two_swap {r : ℕ} (hr : r = 2) (a : Fin r → ℕ)
    (ha1 : a ⟨1, by omega⟩ = 1) :
    (∀ i : Fin r, Multiplicative (ZMod (2 ^ a i))) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ a ⟨0, by omega⟩)) := by
  subst hr
  let eBase : (∀ i : Fin 2, Multiplicative (ZMod (2 ^ a i))) ≃*
      Multiplicative (ZMod (2 ^ a 1)) × Multiplicative (ZMod (2 ^ a 0)) :=
    ⟨⟨fun f ↦ (f 1, f 0), fun p i ↦ match i with | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1,
      fun f ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h2 : 2 ^ a 1 = 2 := by rw [show (1 : Fin 2) = ⟨1, by omega⟩ from rfl, ha1, pow_one]
  exact eBase.trans ((ZMod.ringEquivCongr h2).toAddEquiv.toMultiplicative.prodCongr
    (MulEquiv.refl _))

private lemma isCyclic_of_pi_fin_one {r : ℕ} (hr : r = 1) {A : Type*} [Group A] (a : Fin r → ℕ)
    (e : A ≃* ∀ i : Fin r, Multiplicative (ZMod (2 ^ a i))) : IsCyclic A := by
  subst hr
  have : IsCyclic (∀ i : Fin 1, Multiplicative (ZMod (2 ^ a i))) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨fun _ ↦ Multiplicative.ofAdd 1, _root_.eq_top_iff.mpr
      fun f _ ↦ by
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (f 0))
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, funext fun i ↦ by
          rw [Fin.eq_zero i]; apply Multiplicative.toAdd.injective; simp [hk]⟩⟩
  exact isCyclic_of_surjective e.symm e.symm.surjective

private lemma natCard_ker_verHom_of_isMulCommutative {G : Type u} [Group G] [Finite G]
    [IsMulCommutative G] (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = Nat.card {g : G // g ^ 2 = 1} := by
  have _ : H.FiniteIndex := ⟨by rw [hH]; decide⟩
  have hofH_inj : Function.Injective (Group.Abelianization.of : H →* Group.Abelianization H) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, commutator_eq_bot]
  have hiff (g : G) : Group.Abelianization.of g ∈ (verHom H).ker ↔ g ^ 2 = 1 := by
    rw [MonoidHom.mem_ker, verHom_of_of_isMulCommutative hH g,
      ← map_one (Group.Abelianization.of : H →* Group.Abelianization H), hofH_inj.eq_iff,
        Subtype.ext_iff,
      OneMemClass.coe_one]
  exact Nat.card_congr ⟨fun x ↦ ⟨Group.Abelianization.lift (MonoidHom.id G) x.1, by
      obtain ⟨g, hg⟩ := abelianization_of_surjective G x.1
      rw [← hg, Group.Abelianization.lift_apply_of, MonoidHom.id_apply]
      exact (hiff g).mp (hg.symm ▸ x.2)⟩,
    fun g ↦ ⟨Group.Abelianization.of g.1, (hiff g.1).mpr g.2⟩,
    fun x ↦ Subtype.ext (by obtain ⟨g, hg⟩ := abelianization_of_surjective G x.1; simp [← hg]),
    fun _ ↦ Subtype.ext (by simp)⟩

/-- For any finite commutative $2$-group $G$ and index-$2$ subgroup $H \le G$,
$|\ker(\mathrm{Ver}_H)| \le 2 |M(G)|$. -/
theorem prop1_abelian_twoGroup_bound {G : Type u} [Group G] [Finite G] [IsMulCommutative G]
    (hG : IsPGroup 2 G) (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker ≤ 2 * Nat.card (Group.SchurMultiplier G) := by
  have _ := nontrivial_of_index_eq_two hH
  obtain ⟨r, a, _, hpos, _, _, hker_sq, hM⟩ := exists_antitone_twoPow_decomp hG
  have hsum := tri_le_sum_min hpos
  have hr_le : r ≤ ∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (a p.1.1) (a p.1.2) + 1 := by
    rcases Nat.lt_or_ge r 3 with _ | hr3
    · interval_cases r <;> omega
    · have := rank_le_tri_of_three_le hr3; omega
  rw [natCard_ker_verHom_of_isMulCommutative H hH, hker_sq, hM, ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hr_le

/-- Equality $|\ker(\mathrm{Ver}_H)| = 2 |M(G)|$ holds for a finite commutative $2$-group $G$
and index-$2$ subgroup $H \le G$ if and only if $G$ is cyclic or isomorphic to
$C_2 \times C_{2^a}$ for some $a \ge 1$. -/
theorem prop1_abelian_twoGroup_eq_iff {G : Type u} [Group G] [Finite G] [IsMulCommutative G]
    (hG : IsPGroup 2 G) (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = 2 * Nat.card (Group.SchurMultiplier G) ↔
      IsCyclic G ∨ ∃ (a : ℕ), 1 ≤ a ∧
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ a))) := by
  have _ := nontrivial_of_index_eq_two hH
  obtain ⟨r, a, _, hpos, hanti, ⟨e⟩, hker_sq, hM⟩ := exists_antitone_twoPow_decomp hG
  constructor
  · intro heq
    rw [natCard_ker_verHom_of_isMulCommutative H hH, hker_sq, hM, ← pow_succ'] at heq
    have hreq := Nat.pow_right_injective le_rfl heq
    rcases Nat.lt_trichotomy r 2 with _ | hr_two | hr3
    · exact Or.inl (isCyclic_of_pi_fin_one (by omega) a e)
    · rw [sum_min_fin_two hr_two hanti] at hreq
      exact Or.inr ⟨a ⟨0, by omega⟩, hpos _,
        ⟨e.trans (mulEquiv_fin_two_swap hr_two a (by omega))⟩⟩
    · have := tri_le_sum_min hpos; have := rank_le_tri_of_three_le hr3; omega
  · rintro (hcyc | ⟨b, hb1, ⟨e2⟩⟩)
    · have _ := schurMultiplier_subsingleton_of_isCyclic G
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let _ : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
      obtain ⟨eG⟩ := hG.nonempty_mulEquiv_pi_abelianExponents
      rw [natCard_ker_verHom_of_isMulCommutative H hH, natCard_sq_eq_one_of_mulEquiv eG,
        natCard_sq_eq_one_pi_multiplicative_two_pow hG.one_le_abelianExponents,
        Group.isCyclic_iff_rank_eq_one.mp hcyc, Nat.card_unique]; norm_num
    · let c : Fin 2 → ℕ := ![1, b]
      have hc : ∀ i, 1 ≤ c i := fun i ↦ by fin_cases i <;> simp [c, hb1]
      let e' : G ≃* (∀ i : Fin 2, Multiplicative (ZMod (2 ^ c i))) := e2.trans
        ⟨⟨fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2, fun f ↦ (f 0, f 1),
          fun _ ↦ rfl, fun f ↦ funext fun i ↦ by fin_cases i <;> rfl⟩,
          fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
      rw [natCard_ker_verHom_of_isMulCommutative H hH, natCard_sq_eq_one_of_mulEquiv e',
        natCard_sq_eq_one_pi_multiplicative_two_pow hc, natCard_schurMultiplier_of_mulEquiv e',
        natCard_schurMultiplier_pi_multiplicative_two_pow c, fin_two_pair_univ rfl,
        Finset.sum_singleton]
      change 2 ^ 2 = 2 * 2 ^ min 1 b; rw [min_eq_left hb1]; norm_num

end PropOne

/-! ## 3. P-Groups and Quotient Stability -/

section PGroups

/-- A finite $2$-group $G$ is a **$P$-group** if $|[G, G]| = 2$ and $M(G)$ is trivial. -/
def IsPTypeGroup (G : Type u) [Group G] : Prop :=
  IsPGroup 2 G ∧ Finite G ∧ Nat.card (commutator G) = 2 ∧ Subsingleton (Group.SchurMultiplier G)

/-- Unfolding characterization of `IsPTypeGroup`. -/
theorem isPTypeGroup_def (G : Type u) [Group G] :
    IsPTypeGroup G ↔
      IsPGroup 2 G ∧ Finite G ∧ Nat.card (commutator G) = 2 ∧
        Subsingleton (Group.SchurMultiplier G) := Iff.rfl

private lemma eq_one_or_eq_of_natCard_eq_two {G : Type*} [Group G] {N : Subgroup G}
    (hN : Nat.card N = 2) {z : G} (hz : z ∈ N) (hz1 : z ≠ 1) : ∀ w ∈ N, w = 1 ∨ w = z := by
  classical
  have _ : Finite N := Nat.finite_of_card_ne_zero (by omega); let _ := Fintype.ofFinite ↥N
  have huniv : ({1, (⟨z, hz⟩ : N)} : Finset N) = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_pair (fun h ↦ hz1 (congrArg Subtype.val h).symm),
      ← Nat.card_eq_fintype_card, hN])
  intro w hw; have hm := huniv ▸ Finset.mem_univ (⟨w, hw⟩ : N); simpa [Subtype.ext_iff] using hm

/-- Every normal subgroup $N \trianglelefteq G$ of order $2$ is central ($N \le Z(G)$). -/
theorem normal_le_center_of_card_eq_two {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2) : N ≤ Subgroup.center G := fun n hn ↦
  Subgroup.mem_center_iff.mpr fun g ↦ by
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hne : g * n * g⁻¹ ≠ 1 := fun h ↦ hn1 (mul_left_cancel (mul_right_cancel
        (by simpa [mul_assoc] using h : g * n * g⁻¹ = g * 1 * g⁻¹)))
      exact mul_inv_eq_iff_eq_mul.mp ((eq_one_or_eq_of_natCard_eq_two hN hn hn1 _
        (‹N.Normal›.conj_mem n hn g)).resolve_left hne)

/-- Congruence of `IsPTypeGroup` along group isomorphisms across universes. -/
theorem IsPTypeGroup.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsPTypeGroup G) (e : G ≃* H) : IsPTypeGroup H := by
  have _ := hG.2.1; have _ := hG.2.2.2
  refine ⟨hG.1.of_equiv e, Finite.of_equiv G e.toEquiv, ?_,
    (Group.SchurMultiplier.congr e).symm.toEquiv.subsingleton⟩
  rw [← _root_.map_commutator_of_surjective (f := (e : G →* H)) e.surjective,
    ← Nat.card_congr (e.subgroupMap (commutator G)).toEquiv]; exact hG.2.2.1

/-- For any $P$-group $G$, $|M(G / [G, G])| = 2$ and
$M(G / [G, G]) \simeq+ \mathrm{Additive}([G, G])$. -/
theorem lemma_cor_a {G : Type u} [Group G] (hG : IsPTypeGroup G) :
    Nat.card (Group.SchurMultiplier (G ⧸ commutator G)) = 2 ∧
      Nonempty (Group.SchurMultiplier (G ⧸ commutator G) ≃+ Additive ↥(commutator G)) := by
  have hZc := normal_le_center_of_card_eq_two (commutator G) hG.2.2.1; have _ := hG.2.2.2
  let R := LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' (commutator G)))
  have hR : R = ⊥ := eq_bot_iff.mpr fun _ ⟨x, hx⟩ ↦ by
    rw [← hx, Subsingleton.elim x 0, map_zero]; exact Submodule.zero_mem ⊥
  let e : Group.SchurMultiplier (G ⧸ commutator G) ≃+ Additive ↥(commutator G) :=
    (Submodule.quotEquivOfEqBot R hR).symm.toAddEquiv.trans
      ((cokerSchurMultiplierQuotientAddEquiv (commutator G) hZc).trans
        (MulEquiv.subgroupCongr (inf_idem (commutator G))).toAdditive)
  exact ⟨by rw [Nat.card_congr e.toEquiv, Nat.card_congr Additive.toMul, hG.2.2.1], ⟨e⟩⟩

/-- If $G$ is a $P$-group and $Z \le Z(G)$ is a central subgroup of order $2$ with
$Z \neq [G, G]$, then $G / Z$ is again a $P$-group. -/
theorem lemma_cor_b {G : Type u} [Group G] (hG : IsPTypeGroup G) (Z : Subgroup G) [Z.Normal]
    (hZc : Z ≤ Subgroup.center G) (hZ2 : Nat.card Z = 2) (hZne : Z ≠ commutator G) :
    IsPTypeGroup (G ⧸ Z) := by
  have _ := hG.2.1; have _ := hG.2.2.2
  have hdisj : Z ⊓ commutator G = ⊥ := by_contra fun hne ↦ by
    have hdvd : Nat.card ↥(Z ⊓ commutator G) ∣ 2 := by
      rw [← hZ2, ← Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : Z ⊓ _ ≤ Z)).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    have h2 := ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h1 ↦
      hne (Subgroup.card_eq_one.mp h1)
    exact hZne ((Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, hG.2.2.1])))
  have hmap := _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective Z)
  let φ : commutator G →* commutator (G ⧸ Z) :=
    ((QuotientGroup.mk' Z).comp (commutator G).subtype).codRestrict _ fun x ↦
      hmap ▸ Subgroup.mem_map_of_mem _ x.2
  have hbij : Function.Bijective φ := ⟨(injective_iff_map_eq_one φ).mpr fun x hx ↦ Subtype.ext <| by
      have hxbot : (x : G) ∈ Z ⊓ commutator G :=
        ⟨(QuotientGroup.eq_one_iff (x : G)).mp (Subtype.ext_iff.mp hx), x.2⟩
      rwa [hdisj, Subgroup.mem_bot] at hxbot,
    fun ⟨y, hy⟩ ↦ by rw [← hmap] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hM_card : Nat.card (Group.SchurMultiplier (G ⧸ Z)) = 1 := by
    have hkey := (lemma_key Z hZc).2
    let R := LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))
    have _ : Subsingleton ↥R := ⟨fun a b ↦ Subtype.ext (by
      obtain ⟨x, hx⟩ := a.2; obtain ⟨y, hy⟩ := b.2; rw [← hx, ← hy, Subsingleton.elim x y])⟩
    rw [hdisj, Subgroup.card_bot, Nat.card_unique (α := ↥R), mul_one] at hkey; exact hkey
  exact ⟨hG.1.to_quotient Z, inferInstance, by
    rw [← Nat.card_congr (MulEquiv.ofBijective φ hbij).toEquiv, hG.2.2.1],
    (Nat.card_eq_one_iff_unique.mp hM_card).1⟩

end PGroups

/-! ## 4. Classification of P-Groups (`theorem_main`) -/

section Classification

private lemma mem_center_of_closure_pair {G : Type*} [Group G] {u v z : G}
    (hgen : Subgroup.closure ({u, v} : Set G) = ⊤) (hu : Commute z u) (hv : Commute z v) :
    z ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun y ↦ (Subgroup.mem_centralizer_iff.mp
    ((Subgroup.closure_le (Subgroup.centralizer {z})).mpr
      (by rintro _ (rfl | rfl) _ rfl; exacts [hu.eq, hv.eq]) (hgen ▸ Subgroup.mem_top y))
    z rfl).symm

private lemma isMulCommutative_of_closure_pair {G : Type*} [Group G] {u v : G}
    (hgen : Subgroup.closure ({u, v} : Set G) = ⊤) (hcomm : Commute u v) :
    IsMulCommutative G := by
  have htop : Subgroup.center G = ⊤ := _root_.eq_top_iff.mpr <| hgen ▸ (Subgroup.closure_le _).mpr
    (by rintro _ (rfl | rfl); exacts [mem_center_of_closure_pair hgen (.refl _) hcomm,
      mem_center_of_closure_pair hgen hcomm.symm (.refl _)])
  exact ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a⟩⟩

private lemma closure_pair_mul_left {G : Type*} [Group G] (u v : G) :
    Subgroup.closure ({u * v, u} : Set G) = Subgroup.closure ({u, v} : Set G) := by
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le] <;> rintro g (hg | hg) <;> rw [hg]
  exacts [mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)),
    Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    (by group : u⁻¹ * (u * v) = v) ▸ mul_mem (inv_mem (Subgroup.subset_closure (by simp)))
      (Subgroup.subset_closure (by simp))]

private lemma closure_prod_ofAdd_one_eq_top (m n : ℕ) :
    Subgroup.closure ({(Multiplicative.ofAdd (1 : ZMod m), (1 : Multiplicative (ZMod n))),
      ((1 : Multiplicative (ZMod m)), Multiplicative.ofAdd (1 : ZMod n))} :
      Set (Multiplicative (ZMod m) × Multiplicative (ZMod n))) = ⊤ := by
  rw [_root_.eq_top_iff]; rintro ⟨u, v⟩ _
  obtain ⟨ku, hku⟩ := ZMod.intCast_surjective (Multiplicative.toAdd u)
  obtain ⟨kv, hkv⟩ := ZMod.intCast_surjective (Multiplicative.toAdd v)
  exact (Prod.ext (Multiplicative.toAdd.injective (by simp [hku]))
    (Multiplicative.toAdd.injective (by simp [hkv])) :
    (Multiplicative.ofAdd (1 : ZMod m), (1 : Multiplicative (ZMod n))) ^ ku *
      (1, Multiplicative.ofAdd 1) ^ kv = (u, v)) ▸ mul_mem
    (zpow_mem (Subgroup.subset_closure (by simp)) _)
    (zpow_mem (Subgroup.subset_closure (by simp)) _)

private lemma natCard_prod_multiplicative_zmod (m n : ℕ) :
    Nat.card (Multiplicative (ZMod m) × Multiplicative (ZMod n)) = m * n := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod]

private lemma orderOf_eq_two_pow_succ {G : Type*} [Group G] {u : G} {m : ℕ}
    (h1 : u ^ (2 ^ (m + 1)) = 1) (hne : u ^ (2 ^ m) ≠ 1) : orderOf u = 2 ^ (m + 1) := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h1)
  have hkm : k = m + 1 := by_contra fun h ↦ hne
    (orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow 2 (by omega : k ≤ m)))
  rw [hk, hkm]

private lemma theorem_main_step1 {G : Type u} [Group G] (hG : IsPTypeGroup G) :
    ∃ (a : ℕ), 1 ≤ a ∧ Nonempty ((G ⧸ commutator G) ≃*
      Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2)) := by
  have _ := hG.2.1
  have _ : IsMulCommutative (G ⧸ commutator G) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  obtain ⟨hcardM, _⟩ := lemma_cor_a hG
  have _ : Nontrivial (G ⧸ commutator G) := by_contra fun h ↦ by
    have _ := not_nontrivial_iff_subsingleton.mp h
    have _ := Group.SchurMultiplier.subsingleton_of_isCyclic (G ⧸ commutator G)
    rw [Nat.card_unique] at hcardM; omega
  obtain ⟨r, α, _, hpos, hanti, ⟨eQ⟩, _, hMQ⟩ :=
    exists_antitone_twoPow_decomp (hG.1.to_quotient (commutator G))
  have hsum : ∑ p : {p : Fin r × Fin r // p.1 < p.2}, min (α p.1.1) (α p.1.2) = 1 :=
    (Nat.pow_right_injective le_rfl (by simpa [hcardM] using hMQ)).symm
  have hr2 : r = 2 := by
    rcases Nat.lt_trichotomy r 2 with _ | rfl | hr3
    · obtain rfl : r = 1 := by omega
      have h0 : ∑ p : {p : Fin 1 × Fin 1 // p.1 < p.2}, min (α p.1.1) (α p.1.2) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ absurd p.2 (by omega)
      omega
    · rfl
    · have := tri_le_sum_min hpos; have := rank_le_tri_of_three_le hr3; omega
  rw [sum_min_fin_two hr2 hanti] at hsum
  exact ⟨α ⟨0, by omega⟩, hpos _,
    ⟨eQ.trans ((mulEquiv_fin_two_swap hr2 α hsum).trans MulEquiv.prodComm)⟩⟩

private lemma theorem_main_step2 {G : Type u} [Group G] (hG : IsPTypeGroup G) {a : ℕ}
    (e : (G ⧸ commutator G) ≃* Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2))
    {x y : G} (hx : e (QuotientGroup.mk x) = (Multiplicative.ofAdd 1, 1))
    (hy : e (QuotientGroup.mk y) = (1, Multiplicative.ofAdd 1)) :
    Subgroup.closure ({x, y} : Set G) = ⊤ ∧
      ⁅x, y⁆ ≠ 1 ∧ ⁅x, y⁆ ∈ Subgroup.center G ∧ ⁅x, y⁆ ^ 2 = 1 ∧
      x ^ 2 ∈ Subgroup.center G ∧ y * x * y⁻¹ = x * ⁅x, y⁆ ∧ y ∉ Subgroup.zpowers x ∧
      (x ^ (2 ^ a) = 1 ∨ x ^ (2 ^ a) = ⁅x, y⁆) ∧ (y ^ 2 = 1 ∨ y ^ 2 = ⁅x, y⁆) := by
  let π := e.toMonoidHom.comp (QuotientGroup.mk' (commutator G))
  have hZc := normal_le_center_of_card_eq_two (commutator G) hG.2.2.1
  have hker : π.ker = commutator G := by
    ext g; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      map_eq_one_iff _ e.injective, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hgen : Subgroup.closure ({x, y} : Set G) = ⊤ := closure_lifts_eq_top_of_isStemExtension
    ⟨⟨e.surjective.comp (QuotientGroup.mk'_surjective _), hker ▸ hZc⟩, hker.le⟩
    (by rw [show π '' ({x, y} : Set G) = {(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)}
      from by ext p; simp [π, hx, hy]]; exact closure_prod_ofAdd_one_eq_top (2 ^ a) 2)
  have hz_ne : ⁅x, y⁆ ≠ 1 := fun h1 ↦ not_isMulCommutative_of_natCard_commutator_eq_two hG.2.2.1
    (isMulCommutative_of_closure_pair hgen (commutatorElement_eq_one_iff_commute.mp h1))
  have hz_mem : ⁅x, y⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have hmem_or := eq_one_or_eq_of_natCard_eq_two hG.2.2.1 hz_mem hz_ne
  have hz_cen : ⁅x, y⁆ ∈ Subgroup.center G := hZc hz_mem
  have hz_sq : ⁅x, y⁆ ^ 2 = 1 := by
    have hN : commutator G = Subgroup.zpowers ⁅x, y⁆ := le_antisymm (fun w hw ↦ (hmem_or w hw).elim
      (fun h ↦ h ▸ Subgroup.one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _))
      (Subgroup.zpowers_le.mpr hz_mem)
    exact (by rw [← Nat.card_zpowers, ← hN, hG.2.2.1] : orderOf ⁅x, y⁆ = 2) ▸ pow_orderOf_eq_one _
  have hy_conj : y * x * y⁻¹ = x * ⁅x, y⁆ := by
    have h1 : ⁅y, x⁆ = ⁅x, y⁆ := by
      rw [← commutatorElement_inv x y, inv_eq_of_mul_eq_one_right (sq ⁅x, y⁆ ▸ hz_sq)]
    rw [show y * x * y⁻¹ = ⁅y, x⁆ * x by rw [commutatorElement_def]; group, h1,
      Subgroup.mem_center_iff.mp hz_cen x]
  have hx2_cen : x ^ 2 ∈ Subgroup.center G := mem_center_of_closure_pair hgen
    ((Commute.refl x).pow_left 2) (mul_inv_eq_iff_eq_mul.mp (by
      rw [show y * x ^ 2 * y⁻¹ = (y * x * y⁻¹) ^ 2 by rw [sq, sq]; group, hy_conj,
        (show Commute x ⁅x, y⁆ from Subgroup.mem_center_iff.mp hz_cen x).mul_pow,
        hz_sq, mul_one])).symm
  have hy_notMem : y ∉ Subgroup.zpowers x := by
    rintro ⟨k, hk⟩; have h2 := congrArg (fun g ↦ (π g).2) hk
    change (π (x ^ k)).2 = (π y).2 at h2; rw [map_zpow] at h2; change (π x).2 ^ k = (π y).2 at h2
    rw [show (π x).2 = 1 from congrArg Prod.snd hx,
      show (π y).2 = Multiplicative.ofAdd 1 from congrArg Prod.snd hy, one_zpow] at h2
    exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1) h2
  have hof_pow (m : ℕ) : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  have hxpow_ker : x ^ (2 ^ a) ∈ commutator G := by
    rw [← hker, MonoidHom.mem_ker, map_pow, show π x = (Multiplicative.ofAdd 1, 1) from hx]
    exact Prod.ext (hof_pow _) (one_pow _)
  have hypow_ker : y ^ 2 ∈ commutator G := by
    rw [← hker, MonoidHom.mem_ker, map_pow, show π y = (1, Multiplicative.ofAdd 1) from hy]
    exact Prod.ext (one_pow 2) (hof_pow 2)
  exact ⟨hgen, hz_ne, hz_cen, hz_sq, hx2_cen, hy_conj, hy_notMem,
    hmem_or _ hxpow_ker, hmem_or _ hypow_ker⟩

private lemma false_of_dihedral_rel {G : Type u} [Group G] (hG : IsPTypeGroup G) {u x : G}
    (hu2 : u ^ 2 ≠ 1) (hu4 : u ^ 4 = 1) (hx2 : x ^ 2 = 1) (hconj : x * u * x⁻¹ = u⁻¹)
    (hgen : Subgroup.closure ({u, x} : Set G) = ⊤) : False := by
  have hord : orderOf u = 4 := orderOf_eq_two_pow_succ (m := 1) hu4 hu2
  have hnc := not_isMulCommutative_of_natCard_commutator_eq_two hG.2.2.1
  have hx_not : x ∉ Subgroup.zpowers u := fun hx ↦ hnc <| (isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨u, _root_.eq_top_iff.mpr <| hgen ▸ (Subgroup.closure_le _).mpr <| by
      rintro g (hg | hg) <;> rw [hg]; exacts [Subgroup.mem_zpowers u, hx]⟩).isMulCommutative
  let e : G ≃* DihedralGroup 4 :=
    IsPGroup.mulEquivDihedralTwoPow (n := 3) hord hx2 hconj hx_not hgen
  have h2 := natCard_schurMultiplier_dihedralFour; have _ := hG.2.2.2
  rw [← natCard_schurMultiplier_of_mulEquiv e, Nat.card_unique] at h2; omega

private lemma theorem_main_step3 :
    ∀ (a : ℕ), 1 ≤ a →
      ∀ {G : Type u} [Group G], IsPTypeGroup G →
        ∀ (e : (G ⧸ commutator G) ≃*
          Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2)) (x : G),
          e (QuotientGroup.mk x) = (Multiplicative.ofAdd 1, 1) → x ^ (2 ^ a) ≠ 1 := by
  intro a; induction a with
  | zero => intro ha; omega
  | succ a ih =>
    intro _ G _ hG e x hx hxpow
    obtain ⟨q, hq⟩ := e.surjective (1, Multiplicative.ofAdd 1)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨hgen, hz_ne, hz_cen, hz_sq, hx2_cen, hy_conj, _, _, hy2⟩ :=
      theorem_main_step2 hG e hx hq
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · rw [zero_add, pow_one] at hxpow
      have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (sq x ▸ hxpow)
      rcases hy2 with hy1 | hyz
      · have hu2 : (x * y) ^ 2 = ⁅x, y⁆ := by rw [sq, show (x * y) * (x * y) =
          x * (y * x * y⁻¹) * y ^ 2 by rw [sq]; group, hy_conj, hy1, mul_one, ← mul_assoc, ← sq,
          hxpow, one_mul]
        have hconj : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by rw [mul_inv_rev, hxinv,
          inv_eq_of_mul_eq_one_right (sq y ▸ hy1), show x * (x * y) * x = x ^ 2 * y * x by
            rw [sq]; group, hxpow, one_mul]
        exact false_of_dihedral_rel hG (hu2 ▸ hz_ne) (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
          hu2, hz_sq]) hxpow hconj ((closure_pair_mul_left x y).trans hgen)
      · have hconj : x * y * x⁻¹ = y⁻¹ := by
          have hyinv : y * ⁅x, y⁆ = y⁻¹ := eq_inv_of_mul_eq_one_left <| by
            rw [← hyz, show y * y ^ 2 * y = y ^ 2 * y ^ 2 by group, hyz, ← sq, hz_sq]
          rw [hxinv, show x * y = ⁅x, y⁆ * y * x by rw [commutatorElement_def]; group, mul_assoc,
            mul_assoc, ← sq, hxpow, mul_one, (Subgroup.mem_center_iff.mp hz_cen y).symm, hyinv]
        exact false_of_dihedral_rel hG (hyz ▸ hz_ne) (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
          hyz, hz_sq]) hxpow hconj (by rwa [Set.pair_comm])
    · let w : G := x ^ (2 ^ a); let Z := Subgroup.zpowers w
      have hZc : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr <| (show (x ^ 2) ^ (2 ^ (a - 1)) =
        w by dsimp only [w]; rw [← pow_mul, ← pow_succ']; congr 2; omega) ▸ pow_mem hx2_cen _
      have _ : Z.Normal := Subgroup.normal_of_le_center hZc
      have hw2 : w ^ 2 = 1 := by dsimp only [w]; rw [← pow_mul, mul_comm, ← pow_succ']; exact hxpow
      have hew : e (QuotientGroup.mk w) =
          (Multiplicative.ofAdd ((2 ^ a : ℕ) : ZMod (2 ^ (a + 1))), 1) := by
        change e (QuotientGroup.mk (x ^ (2 ^ a))) = _
        rw [QuotientGroup.mk_pow, map_pow, hx]; ext <;> simp [← ofAdd_nsmul]
      have hw_not_comm : w ∉ commutator G := fun hw_comm ↦ by
        rw [(QuotientGroup.eq_one_iff w).mpr hw_comm, map_one, eq_comm, Prod.mk_eq_one] at hew
        have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (pow_pos
          (by decide) a) ((ZMod.natCast_eq_zero_iff _ _).mp (Multiplicative.ofAdd.injective hew.1)))
        omega
      have hZ2 : Nat.card Z = 2 := by rw [Nat.card_zpowers, ((Nat.dvd_prime Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one hw2)).resolve_left
        (mt orderOf_eq_one_iff.mp fun hw ↦ hw_not_comm (hw ▸ Subgroup.one_mem _))]
      have hGZ : IsPTypeGroup (G ⧸ Z) :=
        lemma_cor_b hG Z hZc hZ2 fun heq ↦ hw_not_comm (heq ▸ Subgroup.mem_zpowers w)
      let c := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ a)) (ZMod (2 ^ a))
      let red := MonoidHom.prodMap c.toAddMonoidHom.toMultiplicative
        (MonoidHom.id (Multiplicative (ZMod 2)))
      let φ := red.comp (e.toMonoidHom.comp (QuotientGroup.mk' (commutator G)))
      have hφ_surj : Function.Surjective φ := fun ⟨u, v⟩ ↦ by
        obtain ⟨q, hq⟩ := e.surjective
          (Multiplicative.ofAdd ((Multiplicative.toAdd u).val : ZMod (2 ^ (a + 1))), v)
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨g, Prod.ext (Multiplicative.toAdd.injective ?_) (by
          change (e (QuotientGroup.mk g)).2 = v; rw [hq])⟩
        change c (Multiplicative.toAdd (e (QuotientGroup.mk g)).1) = _; rw [hq]; simp [c]
      have hZ_ker : Z ≤ φ.ker := Subgroup.zpowers_le.mpr <| MonoidHom.mem_ker.mpr <| by
        change red (e (QuotientGroup.mk w)) = 1; rw [hew]; refine Prod.ext ?_ rfl
        change Multiplicative.ofAdd (c ((2 ^ a : ℕ) : ZMod (2 ^ (a + 1)))) = 1
        rw [map_natCast, ZMod.natCast_self, ofAdd_zero]
      let φ₁ := QuotientGroup.lift Z φ hZ_ker
      let φ₂ := QuotientGroup.lift (commutator (G ⧸ Z)) φ₁
        (Group.Abelianization.commutator_le_ker φ₁)
      have _ := hG.2.1; have _ := hGZ.2.1
      have hcard_Q : Nat.card ((G ⧸ Z) ⧸ commutator (G ⧸ Z)) =
          Nat.card (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2)) := by
        have h1 := natCard_quotient_mul Z; have h2 := natCard_quotient_mul (commutator (G ⧸ Z))
        have hG' := natCard_quotient_mul (commutator G)
        rw [hG.2.2.1, Nat.card_congr e.toEquiv, natCard_prod_multiplicative_zmod] at hG'
        rw [hZ2, ← hG'] at h1; rw [hGZ.2.2.1] at h2
        rw [natCard_prod_multiplicative_zmod, pow_succ'] at *; omega
      let _ := Fintype.ofFinite ((G ⧸ Z) ⧸ commutator (G ⧸ Z))
      let _ := Fintype.ofFinite (Multiplicative (ZMod (2 ^ a)) × Multiplicative (ZMod 2))
      let e' := MulEquiv.ofBijective φ₂ ((Fintype.bijective_iff_surjective_and_card φ₂).mpr
        ⟨fun p ↦ by
          obtain ⟨g, rfl⟩ := hφ_surj p; exact ⟨QuotientGroup.mk (QuotientGroup.mk g), rfl⟩,
          by simpa only [← Nat.card_eq_fintype_card] using hcard_Q⟩)
      have hex' : e' (QuotientGroup.mk (QuotientGroup.mk x : G ⧸ Z)) =
          (Multiplicative.ofAdd 1, 1) := by
        change red (e (QuotientGroup.mk x)) = _; rw [hx]; refine Prod.ext ?_ rfl
        change Multiplicative.ofAdd (c 1) = Multiplicative.ofAdd 1; rw [map_one]
      exact ih ha1 hGZ e' (QuotientGroup.mk x) hex' (by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers w)

/-- **Classification of $P$-groups**: a group $G$ is a $P$-group if and only if $G \simeq* Q_8$ or
$G \simeq* M_{2^n} = \mathrm{Mod}_{2, n-3}$ for some $n \ge 4$. -/
theorem theorem_main {G : Type u} [Group G] :
    IsPTypeGroup G ↔
      Nonempty (G ≃* QuaternionGroup 2) ∨
        ∃ n : ℕ, 4 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3)) := by
  constructor
  · intro hG
    obtain ⟨a, ha1, ⟨e⟩⟩ := theorem_main_step1 hG
    obtain ⟨qx, hqx⟩ := e.surjective (Multiplicative.ofAdd 1, 1)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qx
    obtain ⟨qy, hqy⟩ := e.surjective (1, Multiplicative.ofAdd 1)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qy
    obtain ⟨hgen, _, _, hz_sq, _, hy_conj, hy_notMem, hxpow, hy2⟩ :=
      theorem_main_step2 hG e hqx hqy
    have hx_ne : x ^ (2 ^ a) ≠ 1 := theorem_main_step3 a ha1 hG e x hqx
    have hxz : x ^ (2 ^ a) = ⁅x, y⁆ := hxpow.resolve_left hx_ne
    have hord_x : orderOf x = 2 ^ (a + 1) :=
      orderOf_eq_two_pow_succ (by rw [pow_succ, pow_mul, hxz, hz_sq]) hx_ne
    have hconj_pow : y * x * y⁻¹ = x ^ (2 ^ a + 1) := by
      rw [hy_conj, ← hxz, pow_add, pow_one, (Commute.pow_self x (2 ^ a)).eq]
    rcases Nat.eq_or_lt_of_le ha1 with rfl | _
    · have hord4 : orderOf x = 2 ^ (3 - 1) := by simpa using hord_x
      have hx4 : x ^ 4 = 1 := by rw [← show 2 ^ (1 + 1) = 4 by rfl, ← hord_x, pow_orderOf_eq_one]
      have hconj_inv : y * x * y⁻¹ = x⁻¹ := by
        rw [hconj_pow]; exact eq_inv_of_mul_eq_one_right (by rw [← pow_succ']; exact hx4)
      rcases hy2 with hy1 | hyz
      · exact False.elim (false_of_dihedral_rel hG hx_ne hx4 hy1 hconj_inv hgen)
      · left; exact ⟨IsPGroup.mulEquivQuaternionTwoPow (n := 3) le_rfl hord4
          (by simpa [← hxz] using hyz) hconj_inv hy_notMem hgen⟩
    · right; have _ := hG.2.1
      have hcard_G : Nat.card G = 2 ^ (a + 2) := by
        rw [← natCard_quotient_mul (commutator G), hG.2.2.1, Nat.card_congr e.toEquiv,
          natCard_prod_multiplicative_zmod, show a + 2 = 1 + (a + 1) by omega, pow_add, pow_one]
        ring
      have hnc : ¬ IsCyclic G := fun h ↦
        not_isMulCommutative_of_natCard_commutator_eq_two hG.2.2.1 h.isMulCommutative
      have hy_sq_mem : y ^ 2 ∈ Subgroup.zpowers x := hy2.elim (fun h ↦ h ▸ Subgroup.one_mem _)
        (fun h ↦ by rw [h, ← hxz]; exact pow_mem (Subgroup.mem_zpowers x) _)
      refine ⟨a + 2, by omega, IsPGroup.nonempty_mulEquiv_modular_two_pow (n := a + 2) (by omega)
        hcard_G hnc (by simpa [show a + 2 - 1 = a + 1 by omega] using hord_x)
        hy_notMem hy_sq_mem hgen (by simpa [show a + 2 - 2 = a by omega] using hconj_pow)⟩
  · rintro (hQ | ⟨n, hn, hM⟩)
    · obtain ⟨e⟩ := hQ; exact IsPTypeGroup.of_mulEquiv ⟨IsPGroup.of_card (by
        rw [QuaternionGroup.nat_card]; norm_num : Nat.card (QuaternionGroup 2) = 2 ^ 3),
        inferInstance, natCard_commutator_quaternion_two_pow (k := 1) le_rfl,
        subsingleton_schurMultiplier_quaternionTwo⟩ e.symm
    · obtain ⟨e⟩ := hM
      exact IsPTypeGroup.of_mulEquiv ⟨ModularMaximalCyclicGroup.isPGroup 2 (n - 3),
        ModularMaximalCyclicGroup.finite Nat.prime_two (n - 3),
        ModularMaximalCyclicGroup.natCard_commutator Nat.prime_two (n - 3),
        subsingleton_schurMultiplier_modular_two_pow hn⟩ e.symm

end Classification

/-! ## 5. Transfer Kernel Bound for $|[G, G]| = 2$ -/

section PropTwo

private lemma abelianization_map_verHom_eq_sq {G : Type u} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (hH : H.index = 2) (x : Group.Abelianization G) :
    Group.Abelianization.map H.subtype (verHom H x) = x ^ 2 := by
  obtain ⟨g, rfl⟩ := abelianization_of_surjective G x
  by_cases hg : g ∈ H
  · obtain ⟨t, ht⟩ : ∃ t : G, t ∉ H := by_contra fun h ↦ by
      push Not at h; rw [(_root_.eq_top_iff.mpr fun z _ ↦ h z : H = ⊤), index_top] at hH; omega
    have h1 : Group.Abelianization.of (g⁻¹ * t⁻¹ * g * t) = 1 := MonoidHom.mem_ker.mpr <|
      (Group.Abelianization.ker_of G).symm.le <|
        (show g⁻¹ * t⁻¹ * g * t = ⁅g⁻¹, t⁻¹⁆ by rw [commutatorElement_def]; group) ▸
          Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
    rw [verHom_of_mem_of_index_eq_two hH ht hg, Group.Abelianization.map_of]
    change Group.Abelianization.of (g * (t⁻¹ * g * t)) = (Group.Abelianization.of g) ^ 2
    rw [map_mul, sq, show t⁻¹ * g * t = g * (g⁻¹ * t⁻¹ * g * t) by group, map_mul, h1, mul_one]
  · rw [verHom_of_notMem_of_index_eq_two hH hg, Group.Abelianization.map_of, Subgroup.coe_subtype,
      ← map_pow]

private lemma natCard_ker_verHom_of_mulEquiv {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) (H : Subgroup G) [H.FiniteIndex]
    [(H.map e.toMonoidHom).FiniteIndex] (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker = Nat.card ↥(verHom (H.map e.toMonoidHom)).ker ∧
      (H.map e.toMonoidHom).index = 2 := by
  let H' := H.map e.toMonoidHom; let eH : H ≃* H' := e.subgroupMap H
  let eAb := e.abelianizationCongr; let eAbH := eH.abelianizationCongr
  have hcomm (x : Group.Abelianization G) : verHom H' (eAb x) = eAbH (verHom H x) := by
    obtain ⟨g, rfl⟩ := abelianization_of_surjective G x
    change verHom H' (Group.Abelianization.of (e g)) = eAbH (verHom H (Group.Abelianization.of g))
    rw [verHom_of, verHom_of, MonoidHom.transfer_apply_of_mulEquiv e
      (rfl : H.map e.toMonoidHom = H') (Group.Abelianization.of : H' →* Group.Abelianization H')
      (ϕ := eAbH.toMonoidHom.comp (Group.Abelianization.of : H →* Group.Abelianization H))
      (fun _ ↦ rfl) g, MonoidHom.transfer_comp]; rfl
  exact ⟨Nat.card_congr ⟨fun x ↦ ⟨eAb x.1, by rw [MonoidHom.mem_ker, hcomm,
        MonoidHom.mem_ker.mp x.2, map_one]⟩,
      fun y ↦ ⟨eAb.symm y.1, MonoidHom.mem_ker.mpr <| eAbH.injective <| by
        rw [← hcomm, eAb.apply_symm_apply, MonoidHom.mem_ker.mp y.2, map_one]⟩,
      fun x ↦ Subtype.ext (eAb.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (eAb.apply_symm_apply y.1)⟩,
    by rw [show H.map e.toMonoidHom = H.comap e.symm.toMonoidHom from by ext k; exact
        ⟨fun ⟨g, hg, he⟩ ↦ he ▸ by simpa using hg, fun hk ↦ ⟨e.symm k, hk, e.apply_symm_apply k⟩⟩,
      Subgroup.index_comap_of_surjective _ e.symm.surjective, hH]⟩

private def abelianizationMulEquivQuotient (G : Type u) [Group G] :
    Group.Abelianization G ≃* G ⧸ commutator G :=
  ⟨⟨Group.Abelianization.lift (QuotientGroup.mk' (commutator G)),
    QuotientGroup.lift (commutator G) Group.Abelianization.of fun _ h ↦
      MonoidHom.mem_ker.mpr ((Group.Abelianization.ker_of G).symm.le h),
    fun x ↦ by obtain ⟨g, rfl⟩ := abelianization_of_surjective G x; rfl,
    fun q ↦ by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl⟩, map_mul _⟩

private lemma false_of_isCyclic_abelianization {G : Type u} [Group G]
    (hcomm : Nat.card (commutator G) = 2) (hZc : commutator G ≤ Subgroup.center G)
    (_ : IsCyclic (Group.Abelianization G)) : False := by
  have _ : IsCyclic (G ⧸ commutator G) := isCyclic_of_surjective
    (abelianizationMulEquivQuotient G).toMonoidHom (abelianizationMulEquivQuotient G).surjective
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := G ⧸ commutator G)
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  refine not_isMulCommutative_of_natCard_commutator_eq_two hcomm ⟨⟨fun a b ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq (QuotientGroup.mk a))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hq (QuotientGroup.mk b))
  have mem_cen {k : ℤ} {u : G} (hu : (QuotientGroup.mk g₀ : G ⧸ commutator G) ^ k =
      QuotientGroup.mk u) : g₀ ^ (-k) * u ∈ Subgroup.center G := hZc <|
    (QuotientGroup.eq_one_iff _).mp <| by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ← hu, zpow_neg, inv_mul_cancel]
  have hca := mem_cen hm; have hcb := mem_cen hn
  rw [show a = g₀ ^ m * (g₀ ^ (-m) * a) by group, show b = g₀ ^ n * (g₀ ^ (-n) * b) by group]
  exact (((((Commute.refl g₀).zpow_left m).zpow_right n).mul_right
    (Subgroup.mem_center_iff.mp hcb _)).mul_left ((show Commute (g₀ ^ (-m) * a) (g₀ ^ n) from
      (Subgroup.mem_center_iff.mp hca _).symm).mul_right (show Commute (g₀ ^ (-m) * a)
      (g₀ ^ (-n) * b) from (Subgroup.mem_center_iff.mp hca _).symm))).eq

/-- For any finite $2$-group $G$ with $|[G, G]| = 2$ and any subgroup $H \le G$ of index $2$,
$|\ker(\mathrm{Ver}_H)| \le 2 |M(G)|$. -/
theorem prop2_commutator_card_two_bound {G : Type u} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hcomm : Nat.card (commutator G) = 2) (H : Subgroup G) (hH : H.index = 2) :
    Nat.card ↥(verHom H).ker ≤ 2 * Nat.card (Group.SchurMultiplier G) := by
  have _ : H.FiniteIndex := ⟨by rw [hH]; decide⟩
  have _ : Finite (Group.Abelianization G) := Quotient.finite _
  have _ : Finite (Group.Abelianization H) := Quotient.finite _
  have hZc := normal_le_center_of_card_eq_two (commutator G) hcomm
  let S := {x : Group.Abelianization G // x ^ 2 = 1}
  let fKer : ↥(verHom H).ker → S := fun x ↦ ⟨x.1, by
    simpa [MonoidHom.mem_ker.mp x.2] using (abelianization_map_verHom_eq_sq H hH x.1).symm⟩
  have hker_le_sq : Nat.card ↥(verHom H).ker ≤ Nat.card S := by
    let _ := Fintype.ofFinite ↥(verHom H).ker; let _ := Fintype.ofFinite S
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective fKer fun _ _ hab ↦
      Subtype.ext (congrArg (Subtype.val : S → _) hab)
  have _ : Nontrivial (Group.Abelianization G) := by_contra fun h ↦ by
    have _ := not_nontrivial_iff_subsingleton.mp h
    exact false_of_isCyclic_abelianization hcomm hZc inferInstance
  obtain ⟨r, a, _, hpos, hanti, ⟨eAb⟩, hsq_card, hM_ab⟩ := exists_antitone_twoPow_decomp
    (hG.of_surjective Group.Abelianization.of (abelianization_of_surjective G))
  have hr2 : 2 ≤ r := by_contra fun _ ↦
    false_of_isCyclic_abelianization hcomm hZc (isCyclic_of_pi_fin_one (by omega) a eAb)
  have hM_bound : Nat.card (Group.SchurMultiplier (Group.Abelianization G)) ≤
      2 * Nat.card (Group.SchurMultiplier G) := by
    rw [natCard_schurMultiplier_of_mulEquiv (abelianizationMulEquivQuotient G)]
    have hkey := (lemma_key (commutator G) hZc).2; rw [inf_idem, hcomm] at hkey
    let f := Group.SchurMultiplier.map (QuotientGroup.mk' (commutator G))
    have hR_le : Nat.card ↥(LinearMap.range f) ≤ Nat.card (Group.SchurMultiplier G) := by
      let _ := Fintype.ofFinite (Group.SchurMultiplier G)
      let _ := Fintype.ofFinite ↥(LinearMap.range f)
      simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective
        f.rangeRestrict (LinearMap.surjective_rangeRestrict _)
    rw [hkey]; exact Nat.mul_le_mul_left 2 hR_le
  rw [hM_ab] at hM_bound
  rcases Nat.lt_or_ge r 3 with _ | hr3
  · have hr_eq : r = 2 := by omega
    rw [sum_min_fin_two hr_eq hanti] at hM_bound
    have hker4 : Nat.card ↥(verHom H).ker ≤ 4 := by simpa [hr_eq] using hker_le_sq.trans_eq hsq_card
    rcases Nat.lt_or_ge (a ⟨1, by omega⟩) 2 with hb1 | hb2
    · rcases (by have := Nat.card_pos (α := Group.SchurMultiplier G); omega :
          Nat.card (Group.SchurMultiplier G) = 1 ∨
            2 ≤ Nat.card (Group.SchurMultiplier G)) with hM1 | hM2
      · have hPG : IsPTypeGroup G :=
          ⟨hG, inferInstance, hcomm, (Nat.card_eq_one_iff_unique.mp hM1).1⟩
        rcases theorem_main.mp hPG with hQ | ⟨n, hn, hM⟩
        · obtain ⟨e⟩ := hQ; have _ := H.finiteIndex_of_map_eq e.toMonoidHom e.surjective rfl
          obtain ⟨hker_eq, hidx⟩ := natCard_ker_verHom_of_mulEquiv e H hH
          rw [hker_eq, natCard_ker_verHom_quaternionTwo _ hidx, hM1]
        · obtain ⟨e⟩ := hM; have _ := H.finiteIndex_of_map_eq e.toMonoidHom e.surjective rfl
          obtain ⟨hker_eq, hidx⟩ := natCard_ker_verHom_of_mulEquiv e H hH
          rw [hker_eq, natCard_ker_verHom_modular_two_pow hn _ hidx, hM1]
      · omega
    · exact le_trans hker4 ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb2).trans hM_bound)
  · exact (hker_le_sq.trans_eq hsq_card).trans <| (Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      ((rank_le_tri_of_three_le hr3).trans (tri_le_sum_min hpos))).trans hM_bound

end PropTwo

end Papers.arxiv_2610_38640
