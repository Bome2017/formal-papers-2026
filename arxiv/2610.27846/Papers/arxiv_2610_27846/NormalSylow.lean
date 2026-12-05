module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Preliminaries

import PaperLib.GroupTheory.ElementOrderSum.NonCyclicBound
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Positivity

/-!
# Groups Containing a Cyclic Normal Sylow Subgroup for `arXiv:2610.27846`

Formalization of Section 4 of Pálfy--Simonyi, "Finite groups with large
sum of element orders compared to cyclic groups" (`arXiv:2610.27846`), establishing the structure of
the conjugation action of a Schur--Zassenhaus complement, Equations `(2)` and `(3)`, and
Proposition 2 showing that $\psi'(G) > 97/301$ forces a
cyclic subgroup of index $2$.

## Main declarations

* `Papers.arxiv_2610_27846.normal_cyclic_sylow_complement_facts`: for a cyclic normal
  non-central Sylow $p$-subgroup $P$ with complement $H$, $p > 2$, $K = C_H(P) \trianglelefteq H$,
  $1 < |H : K| \mid p - 1$, and elements of $H \setminus C_G(P)$ act fixed-point-freely on $P$.
* `Papers.arxiv_2610_27846.eq1_elementOrderSum_normal_cyclic_sylow`: Eq. `\label{eq1}`,
  $\psi(G) = (\psi(|P|) - |P|)\psi(K) + |P|\psi(H)$.
* `Papers.arxiv_2610_27846.eq2_normalizedElementOrderSum_normal_cyclic_sylow`: Eq. `\label{eq2}`,
  exact normalized decomposition for $\psi'(G)$.
* `Papers.arxiv_2610_27846.prop2_exists_isCyclic_index_two`: Proposition 2,
  if $G$ has a cyclic normal non-central Sylow $p$-subgroup ($p$ the largest prime divisor of
  $|G|$) and $\psi'(G) > 97/301$, then $G$ contains a cyclic subgroup of index $2$.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 365--368: `normal_cyclic_sylow_complement_facts`.
* Lines 369--371 (Eq. `\label{eq1}`): `eq1_elementOrderSum_normal_cyclic_sylow`.
* Lines 373--375 (Eq. `\label{eq2}`): `eq2_normalizedElementOrderSum_normal_cyclic_sylow`.
* Lines 360--396: `prop2_exists_isCyclic_index_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

/-! ### Complement Action and Equations `(2)` and `(3)` -/

section EquationsOneTwo

private lemma coprime_card_complement {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) {H : Subgroup G}
    (hcompl : (P : Subgroup G).IsComplement' H) : p.Coprime (Nat.card H) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : Nat.card (P : Subgroup G) * Nat.card H = Nat.card G := hcompl.card_mul_card
  have h2 : Nat.card (P : Subgroup G) * (P : Subgroup G).index = Nat.card G := P.card_mul_index
  have hpos : 0 < Nat.card (P : Subgroup G) := Nat.card_pos
  have hcard_H : Nat.card H = (P : Subgroup G).index :=
    Nat.mul_left_cancel hpos (h1.trans h2.symm)
  rw [hcard_H]
  exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index

private lemma sub_one_mul_geom_sum_ns (r m : ℕ) (hr1 : 1 ≤ r) :
    (r - 1) * (∑ i ∈ Finset.range m, r ^ i) = r ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.one_le_pow k r (by omega)
    have h2 := Nat.one_le_pow (k + 1) r (by omega)
    zify [hr1, h1, h2]
    ring

private lemma modEq_one_of_pow_modEq_one {p r m k : ℕ} (hp : p.Prime)
    (hcop : p.Coprime m) (hr1 : 1 ≤ r) (hmodp : r ≡ 1 [MOD p]) (hmodpk : r ^ m ≡ 1 [MOD p ^ k]) :
    r ≡ 1 [MOD p ^ k] := by
  have hsum_mod : ∀ t : ℕ, ∑ i ∈ Finset.range t, r ^ i ≡ t [MOD p] := fun t ↦ by
    induction t with
    | zero => simp [Nat.ModEq]
    | succ j ih => rw [Finset.sum_range_succ]; simpa using ih.add (hmodp.pow j)
  have hcop_sum : p.Coprime (∑ i ∈ Finset.range m, r ^ i) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Nat.modEq_zero_iff_dvd.mp ((hsum_mod m).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))))
  exact ((Nat.modEq_iff_dvd' hr1).mpr ((hcop_sum.pow_left k).dvd_of_dvd_mul_right (by
    rw [sub_one_mul_geom_sum_ns r m hr1]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mp hmodpk.symm))).symm

/-- Structural properties of a complement $H$ to a cyclic normal non-central Sylow $p$-subgroup $P$
(`Largesum.tex:365-368`): $2 < p$, $K = C_H(P) \trianglelefteq H$, $1 < |H : K| \mid p - 1$, and
every $h \in H \setminus C_G(P)$ acts fixed-point-freely on $P$. -/
theorem normal_cyclic_sylow_complement_facts {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hPZ : ¬ (P : Subgroup G) ≤ Subgroup.center G)
    {H : Subgroup G} (hcompl : (P : Subgroup G).IsComplement' H) :
    let K : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
    2 < p ∧ K.Normal ∧ 1 < K.index ∧ K.index ∣ p - 1 ∧
      ∀ h ∈ H, h ∉ Subgroup.centralizer ((P : Subgroup G) : Set G) →
        ∀ x ∈ P, h * x * h⁻¹ = x → x = 1 := by
  intro K
  have : Fact p.Prime := ⟨hp⟩
  have hcop_H : p.Coprime (Nat.card H) := coprime_card_complement hp P hcompl
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hP_bot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by rw [hk, hk0, pow_zero])
    exact hPZ (fun x hx ↦ by
      rw [hP_bot, Subgroup.mem_bot] at hx
      rw [hx]
      exact (Subgroup.center G).one_mem)
  let φ : H →* MulAut P :=
    { toFun := fun h ↦
        { toFun := fun x ↦ ⟨(h : G) * (x : G) * (h : G)⁻¹,
            ‹(P : Subgroup G).Normal›.conj_mem _ x.2 h⟩
          invFun := fun x ↦ ⟨(h : G)⁻¹ * (x : G) * (h : G), by
            have := ‹(P : Subgroup G).Normal›.conj_mem _ x.2 (h : G)⁻¹
            simpa using this⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group)
          map_mul' := fun x y ↦ Subtype.ext (by
            change (h : G) * ((x : G) * (y : G)) * (h : G)⁻¹ =
              ((h : G) * (x : G) * (h : G)⁻¹) * ((h : G) * (y : G) * (h : G)⁻¹)
            group) }
      map_one' := by ext x; simp
      map_mul' := fun h₁ h₂ ↦ by ext x; simp [mul_assoc] }
  have hker_eq : φ.ker = K := by
    ext h
    rw [MonoidHom.mem_ker, MulEquiv.ext_iff]
    refine ⟨fun hx x hxP ↦ ?_, fun hx ⟨x, hxP⟩ ↦ Subtype.ext ?_⟩
    · have h1 : (h : G) * x * (h : G)⁻¹ = x := congrArg Subtype.val (hx ⟨x, hxP⟩)
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · exact mul_inv_eq_iff_eq_mul.mpr (hx x hxP).symm
  have hK_norm : K.Normal := hker_eq ▸ MonoidHom.normal_ker φ
  have hK_dvd_tot : K.index ∣ (Nat.card P).totient := by
    rw [← hker_eq, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, ← IsCyclic.card_mulAut]
    exact Subgroup.card_subgroup_dvd_card φ.range
  rw [hk, Nat.totient_prime_pow hp hk_pos] at hK_dvd_tot
  have hcop_K : p.Coprime K.index := hcop_H.coprime_dvd_right K.index_dvd_card
  have hK_dvd_pm1 : K.index ∣ p - 1 :=
    (hcop_K.symm.pow_right (k - 1)).dvd_of_dvd_mul_left hK_dvd_tot
  have hK_gt1 : 1 < K.index := by
    by_contra hle
    have hpos : 0 < K.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
    have hK_top : K = ⊤ := Subgroup.index_eq_one.mp (by omega)
    have hH_cent : H ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := fun h hh ↦ by
      have hm : (⟨h, hh⟩ : H) ∈ K := hK_top ▸ Subgroup.mem_top _
      exact hm
    have hP_cent : (P : Subgroup G) ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      let _ : CommGroup P := ‹IsCyclic P›.commGroup
      intro a ha b hb
      exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
    have hcent_top : Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ :=
      top_le_iff.mp (hcompl.sup_eq_top ▸ sup_le hP_cent hH_cent)
    exact hPZ fun x hx ↦ Subgroup.mem_center_iff.mpr fun g ↦
      ((hcent_top ▸ Subgroup.mem_top g :
        g ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) x hx).symm
  have hp_gt2 : 2 < p := by
    have hdvd := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hK_dvd_pm1
    omega
  refine ⟨hp_gt2, hK_norm, hK_gt1, hK_dvd_pm1, fun h hh hnot x hx hconj ↦ ?_⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic P›
  have hg_ord : orderOf (g : G) = p ^ k := by rw [Subgroup.orderOf_coe, hg, hk]
  have hg_gen : ∀ a : P, ∃ s : ℕ, (g : G) ^ s = (a : G) := fun a ↦ by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hg])
    obtain ⟨z, hz⟩ : a ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top a
    dsimp only at hz
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hz' : g ^ (z % (orderOf g : ℤ)).toNat = a := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf, hz]
    exact_mod_cast congrArg Subtype.val hz'
  obtain ⟨r, hr⟩ := hg_gen ⟨h * (g : G) * h⁻¹, ‹(P : Subgroup G).Normal›.conj_mem _ g.2 h⟩
  dsimp only at hr
  have hconj_pow : ∀ j : ℕ, h ^ j * (g : G) * (h ^ j)⁻¹ = (g : G) ^ (r ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        h ^ (j + 1) * (g : G) * (h ^ (j + 1))⁻¹
            = h * (h ^ j * (g : G) * (h ^ j)⁻¹) * h⁻¹ := by rw [pow_succ', mul_inv_rev]; group
        _ = (h * (g : G) * h⁻¹) ^ (r ^ j) := by
              rw [ih, ← MulAut.conj_apply h, map_pow, MulAut.conj_apply]
        _ = (g : G) ^ (r ^ (j + 1)) := by rw [← hr, ← pow_mul, pow_succ']
  set m := orderOf h
  have hcop_m : p.Coprime m := by
    have hdvd : m ∣ Nat.card H := by
      change orderOf ((⟨h, hh⟩ : H) : G) ∣ Nat.card H
      rw [Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard (⟨h, hh⟩ : H)
    exact hcop_H.coprime_dvd_right hdvd
  have hrm_mod : r ^ m ≡ 1 [MOD p ^ k] := by
    have h1 : (g : G) ^ (r ^ m) = (g : G) ^ 1 := by
      rw [← hconj_pow m, pow_orderOf_eq_one]; simp
    rwa [pow_eq_pow_iff_modEq, hg_ord] at h1
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    rw [hr0, zero_pow (orderOf_pos h).ne', Nat.ModEq, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at hrm_mod
    omega
  have hr_nmodpk : ¬ r ≡ 1 [MOD p ^ k] := fun hmodpk ↦ hnot fun a ha ↦ by
    obtain ⟨s, hs⟩ := hg_gen ⟨a, ha⟩
    dsimp only at hs
    have hga : (g : G) ^ r = (g : G) := by
      nth_rw 2 [← pow_one (g : G)]
      rw [pow_eq_pow_iff_modEq, hg_ord]
      exact hmodpk
    have hconj_g : h * (g : G) * h⁻¹ = (g : G) := by rw [← hr, hga]
    have hconj_a : h * a * h⁻¹ = a := by
      rw [← hs, ← MulAut.conj_apply h, map_pow, MulAut.conj_apply, hconj_g]
    exact (mul_inv_eq_iff_eq_mul.mp hconj_a).symm
  have hcop_r1 : p.Coprime (r - 1) := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hr_nmodpk (modEq_one_of_pow_modEq_one hp hcop_m hr1
      ((Nat.modEq_iff_dvd' hr1).mpr hdvd).symm hrm_mod)
  obtain ⟨s, hs⟩ := hg_gen ⟨x, hx⟩
  dsimp only at hs
  have hxs_conj : (g : G) ^ (r * s) = (g : G) ^ s := by
    calc
      (g : G) ^ (r * s) = ((g : G) ^ r) ^ s := by rw [pow_mul]
      _ = (h * (g : G) * h⁻¹) ^ s := by rw [hr]
      _ = h * (g : G) ^ s * h⁻¹ := by
            rw [← MulAut.conj_apply h, ← map_pow, MulAut.conj_apply]
      _ = h * x * h⁻¹ := by rw [hs]
      _ = x := hconj
      _ = (g : G) ^ s := hs.symm
  have hmod_rs : r * s ≡ s [MOD p ^ k] := by
    rwa [← hg_ord, ← pow_eq_pow_iff_modEq]
  have hpk_dvd : p ^ k ∣ (r - 1) * s := by
    have hs_le : s ≤ r * s := Nat.le_mul_of_pos_left s hr1
    rw [Nat.sub_mul, one_mul]
    exact (Nat.modEq_iff_dvd' hs_le).mp hmod_rs.symm
  have hpk_dvd_s : p ^ k ∣ s := (hcop_r1.pow_left k).dvd_of_dvd_mul_left hpk_dvd
  rw [← hs]
  exact orderOf_dvd_iff_pow_eq_one.mp (hg_ord ▸ hpk_dvd_s)

/-- **Equation `(2)`** (`\label{eq1}`, `Largesum.tex:370`): for a cyclic normal Sylow $p$-subgroup
$P \trianglelefteq G$ with complement $H$ and $K = C_H(P)$,
$\psi(G) = (\psi(|P|) - |P|)\psi(K) + |P|\psi(H)$. -/
theorem eq1_elementOrderSum_normal_cyclic_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    {H : Subgroup G} (hcompl : (P : Subgroup G).IsComplement' H) :
    let K : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
    Monoid.elementOrderSum G =
      (Nat.cyclicElementOrderSum (Nat.card P) - Nat.card P) * Monoid.elementOrderSum K +
        Nat.card P * Monoid.elementOrderSum H := by
  intro K
  have hcop_H : p.Coprime (Nat.card H) := coprime_card_complement hp P hcompl
  have h1 := Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp P.isPGroup
    hcop_H hcompl
  let eK : ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) ≃* K :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun y ↦ ⟨y.1, y.2, y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hK_eq :
      Monoid.elementOrderSum ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) =
        Monoid.elementOrderSum K :=
    Monoid.elementOrderSum_congr eK
  rw [h1, hK_eq, IsCyclic.elementOrderSum_eq P]
  ring

/-- **Equation `(3)`** (`\label{eq2}`, `Largesum.tex:374`): normalized form of Eq. `\label{eq1}`
for $\psi'(G)$ when $P \trianglelefteq G$ is a cyclic Sylow $p$-subgroup with complement $H$ and
$K = C_H(P)$. -/
theorem eq2_normalizedElementOrderSum_normal_cyclic_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    {H : Subgroup G} (hcompl : (P : Subgroup G).IsComplement' H) :
    let K : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
    Group.normalizedElementOrderSum G =
      (1 - (Nat.card P : ℚ) / Nat.cyclicElementOrderSum (Nat.card P)) *
        ((Nat.cyclicElementOrderSum (Nat.card K) : ℚ) /
          Nat.cyclicElementOrderSum (Nat.card H)) *
        Group.normalizedElementOrderSum K +
      ((Nat.card P : ℚ) / Nat.cyclicElementOrderSum (Nat.card P)) *
        Group.normalizedElementOrderSum H := by
  intro K
  have hcop_H : p.Coprime (Nat.card H) := coprime_card_complement hp P hcompl
  have h1 := Group.normalizedElementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp P.isPGroup
    hcop_H hcompl
  let eK : ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) ≃* K :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun y ↦ ⟨y.1, y.2, y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hK_eq :
      Monoid.elementOrderSum ↥(Subgroup.centralizer ((P : Subgroup G) : Set G) ⊓ H) =
        Monoid.elementOrderSum K :=
    Monoid.elementOrderSum_congr eK
  have hK_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card K) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  have hH_pos : (0 : ℚ) < Nat.cyclicElementOrderSum (Nat.card H) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos)
  rw [h1, hK_eq, Group.normalizedElementOrderSum_def K]
  field_simp [hK_pos.ne', hH_pos.ne']
  ring

end EquationsOneTwo

/-! ### Proposition 2: Existence of a Cyclic Subgroup of Index 2 -/

section PropositionTwo

private lemma card_sup_of_normal_disjoint_ns {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal] (hdisj : Disjoint N K) :
    Nat.card ↥(N ⊔ K) = Nat.card N * Nat.card K := by
  have hrel := QuotientGroup.quotientInfEquivProdNormalQuotient K N
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (K ⊔ N))
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf K)
  have hc1 : Nat.card (N.subgroupOf (K ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hsub_bot : N.subgroupOf K = ⊥ := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    exact ⟨fun hx ↦ Subtype.ext (Subgroup.mem_bot.mp ((disjoint_iff.mp hdisj) ▸
      (⟨hx, x.2⟩ : (x : G) ∈ N ⊓ K))), fun hx ↦ hx ▸ N.one_mem⟩
  have hc2 : Nat.card (N.subgroupOf K) = 1 := by rw [hsub_bot, Subgroup.card_bot]
  have hq : Nat.card (K ⧸ N.subgroupOf K) = Nat.card (↥(K ⊔ N) ⧸ N.subgroupOf (K ⊔ N)) :=
    Nat.card_congr hrel.toEquiv
  rw [hc1] at h1
  rw [hc2, mul_one, hq] at h2
  rw [sup_comm N K, h1, h2, mul_comm]

private lemma seven_le_cyclicElementOrderSum_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    7 ≤ Nat.cyclicElementOrderSum t := by
  rcases eq_or_lt_of_le ht with rfl | ht4
  · rw [Nat.cyclicElementOrderSum_three]
  · have htot_pos : 0 < t.totient := Nat.totient_pos.mpr (by omega)
    obtain ⟨m, hm⟩ := Nat.totient_even (by omega : 2 < t)
    have htot2 : 2 ≤ t.totient := by omega
    have hmul := mul_totient_le_cyclicElementOrderSum (by omega : 0 < t)
    nlinarith

private lemma elementOrderSum_two_pow_sub_case {G : Type*} [Group G] [Finite G]
    (P : Sylow 3 G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hP_card : Nat.card P = 3) {H : Subgroup G} (hcompl : (P : Subgroup G).IsComplement' H)
    (hK_idx : ((Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H).index = 2)
    (hK_nc : ¬ IsCyclic ↥((Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H))
    (h3cop : (3 : ℕ).Coprime (Nat.card H)) (hH_pg : IsPGroup 2 H) :
    Group.normalizedElementOrderSum G ≤ 97 / 301 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hH_pg
  have ha1 : 1 ≤ a := by
    by_contra h0
    have hlag := K.card_mul_index
    rw [hK_idx, ha, (by omega : a = 0), pow_zero] at hlag
    omega
  have hK_card : Nat.card K = 2 ^ (a - 1) := by
    have hlag := K.card_mul_index
    rw [hK_idx, ha, show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ, show a - 1 + 1 = a by omega]]
      at hlag
    exact Nat.mul_right_cancel (by decide : 0 < 2) hlag
  have ha3 : 3 ≤ a := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : a - 1 ≤ 1) with h0 | h1
    · have : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (by rw [hK_card, h0]; simp)
      exact hK_nc isCyclic_of_subsingleton
    · exact hK_nc (isCyclic_of_prime_card (by rw [hK_card, h1, pow_one]))
  have hH_nc : ¬ IsCyclic H := fun _ ↦ hK_nc inferInstance
  have hord_le : ∀ x : H, orderOf x ≤ 2 ^ (a - 1) := fun x ↦ by
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (ha ▸ orderOf_dvd_natCard x)
    have hr_ne : r ≠ a := fun hra ↦
      hH_nc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, by rw [hr, hra, ha]⟩)
    have hr_lt : r < a := lt_of_le_of_ne
      ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
        (hr ▸ ha ▸ orderOf_dvd_natCard x)) hr_ne
    rw [hr]
    exact Nat.pow_le_pow_right two_pos (by omega)
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  have hK_fcard : (Finset.univ.filter fun x : H ↦ x ∈ K).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : K))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
  have hKc_fcard : (Finset.univ.filter fun x : H ↦ x ∉ K).card = Nat.card H - Nat.card K := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H)
      (fun x : H ↦ x ∈ K) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at htot
    rw [hK_fcard] at htot
    omega
  have hK_fsum : ∑ x ∈ Finset.univ.filter (fun x : H ↦ x ∈ K), orderOf x =
      Monoid.elementOrderSum K := by
    rw [Monoid.elementOrderSum_eq_sum]
    exact Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : K))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun x hx ↦ Subgroup.orderOf_coe (⟨x, (Finset.mem_filter.mp hx).2⟩ : K))
  have hH_le : Monoid.elementOrderSum H ≤
      Monoid.elementOrderSum K + (Nat.card H - Nat.card K) * 2 ^ (a - 1) := by
    rw [Monoid.elementOrderSum_eq_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H) (fun x : H ↦ x ∈ K),
      hK_fsum]
    exact Nat.add_le_add_left ((Finset.sum_le_sum fun x _ ↦ hord_le x).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hKc_fcard])) _
  set A : ℚ := (Nat.cyclicElementOrderSum (2 ^ a) : ℚ)
  have hA_eq : A = ((2 : ℚ) ^ (2 * a + 1) + 1) / 3 := by
    simpa [A, show (2 : ℚ) + 1 = 3 by norm_num] using Nat.prime_two.cast_cyclicElementOrderSum_pow a
  have hA_ge : 43 ≤ A := by
    have h43 : (Nat.cyclicElementOrderSum (2 ^ 3) : ℚ) = 43 := by
      rw [Nat.prime_two.cast_cyclicElementOrderSum_pow 3]; norm_num
    have hle : (Nat.cyclicElementOrderSum (2 ^ 3) : ℚ) ≤ A := by
      dsimp [A]
      exact_mod_cast Nat.cyclicElementOrderSum_mono_dvd (Nat.pow_dvd_pow 2 ha3) (pow_pos two_pos a)
    linarith
  have hpred_eq : (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) = (A + 1) / 4 := by
    rw [Nat.prime_two.cast_cyclicElementOrderSum_pow (a - 1), hA_eq]
    have hpow : (2 : ℚ) ^ (2 * a + 1) = 4 * (2 : ℚ) ^ (2 * (a - 1) + 1) := by
      rw [show 2 * a + 1 = 2 + (2 * (a - 1) + 1) by omega, pow_add]; ring
    rw [hpow]; ring
  have hK_psi : (Monoid.elementOrderSum K : ℚ) ≤ (7 / 11 : ℚ) * ((A + 1) / 4) := by
    have h7 := Group.normalizedElementOrderSum_le_seven_div_eleven hK_nc
    rw [Group.normalizedElementOrderSum_def, hK_card, hpred_eq] at h7
    exact (div_le_iff₀ (by linarith : (0 : ℚ) < (A + 1) / 4)).mp h7
  have hdiff_eq :
      ((Nat.card H - Nat.card K : ℕ) : ℚ) * ((2 ^ (a - 1) : ℕ) : ℚ) = (3 * A - 1) / 8 := by
    have hle_HK : Nat.card K ≤ Nat.card H := by
      rw [hK_card, ha]; exact Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.cast_sub hle_HK, hK_card, ha, hA_eq]
    have h1 : (2 : ℚ) ^ a = 2 * (2 : ℚ) ^ (a - 1) := by
      rw [← pow_succ', show a - 1 + 1 = a by omega]
    have h2 : (2 : ℚ) ^ (2 * a + 1) = 8 * ((2 : ℚ) ^ (a - 1)) ^ 2 := by
      rw [show 2 * a + 1 = 3 + (a - 1) * 2 by omega, pow_add, pow_mul]; norm_num
    push_cast
    rw [h1, h2]
    ring
  have heq1 := eq1_elementOrderSum_normal_cyclic_sylow Nat.prime_three P hcompl
  change _ = _ at heq1
  rw [hP_card, Nat.cyclicElementOrderSum_three] at heq1
  have heq1Q : (Monoid.elementOrderSum G : ℚ) =
      4 * (Monoid.elementOrderSum K : ℚ) + 3 * (Monoid.elementOrderSum H : ℚ) := by
    exact_mod_cast heq1
  have hH_leQ : (Monoid.elementOrderSum H : ℚ) ≤
      (Monoid.elementOrderSum K : ℚ) + (3 * A - 1) / 8 := by
    rw [← hdiff_eq]; exact_mod_cast hH_le
  have hG_le : (Monoid.elementOrderSum G : ℚ) ≤ (97 / 301 : ℚ) * (7 * A) := by
    have h1 : (Monoid.elementOrderSum G : ℚ) ≤ (197 / 88 : ℚ) * A + 65 / 88 := by linarith
    linarith
  have hG_cyc : (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) = 7 * A := by
    have hcardG : Nat.card G = 3 * Nat.card H := by rw [← hP_card]; exact hcompl.card_mul_card.symm
    rw [hcardG, h3cop.cyclicElementOrderSum_mul, Nat.cyclicElementOrderSum_three, ha]
    push_cast; rfl
  rw [Group.normalizedElementOrderSum_def, hG_cyc]
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < 7 * A)).mpr hG_le

private lemma prop2_aux {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp_max : p = (Nat.card G).maxPrimeFac) (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hPZ : ¬ (P : Subgroup G) ≤ Subgroup.center G) (hP_gt1 : 1 < Nat.card P)
    (hpsi : 97 / 301 < Group.normalizedElementOrderSum G) :
    ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hk_pos : 1 ≤ k := by
    by_contra h0; rw [hk, (by omega : k = 0), pow_zero] at hP_gt1; omega
  have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index :=
    hk ▸ (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left k
  obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
  have hcop_H : p.Coprime (Nat.card H) := coprime_card_complement hp P hcompl
  obtain ⟨hp_gt2, hK_norm, hK_gt1, hK_dvd, _⟩ :=
    normal_cyclic_sylow_complement_facts hp P hPZ hcompl
  let K : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
  set t := K.index
  have hβ_le : (Nat.cyclicElementOrderSum (Nat.card K) : ℚ) /
      (Nat.cyclicElementOrderSum (Nat.card H) : ℚ) ≤
      1 / (Nat.cyclicElementOrderSum t : ℚ) := by
    simpa only [t, Subgroup.index_eq_card] using cyclicElementOrderSum_subgroup_div_le K
  have heq2 := eq2_normalizedElementOrderSum_normal_cyclic_sylow hp P hcompl
  dsimp only at heq2
  set α : ℚ := (Nat.card P : ℚ) / (Nat.cyclicElementOrderSum (Nat.card P) : ℚ)
  set β : ℚ := (Nat.cyclicElementOrderSum (Nat.card K) : ℚ) /
    (Nat.cyclicElementOrderSum (Nat.card H) : ℚ)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))]
    exact_mod_cast (IsCyclic.elementOrderSum_eq P ▸ Monoid.card_le_elementOrderSum P)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
  have hψK_le1 : Group.normalizedElementOrderSum K ≤ 1 := Group.normalizedElementOrderSum_le_one K
  have hψH_le1 : Group.normalizedElementOrderSum H ≤ 1 := Group.normalizedElementOrderSum_le_one H
  have hψK_pos : 0 < Group.normalizedElementOrderSum K := Group.normalizedElementOrderSum_pos K
  have ht2 : t = 2 := by
    by_contra ht_ne
    have ht3 : 3 ≤ t := by omega
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have hp3 : p ≠ 3 := fun h3 ↦ by
        rw [h3] at hK_dvd; have hle := Nat.le_of_dvd (by decide) hK_dvd
        dsimp only [t] at ht3; omega
      have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
      omega
    have hψt7 : (7 : ℚ) ≤ Nat.cyclicElementOrderSum t := by
      exact_mod_cast seven_le_cyclicElementOrderSum_of_three_le ht3
    have hβ_le_7 : β ≤ 1 / 7 := hβ_le.trans (one_div_le_one_div_of_le (by norm_num) hψt7)
    have hP_ge5 : 5 ≤ Nat.card P := le_trans hp5 (hk ▸ Nat.le_self_pow (by omega) p)
    by_cases hP5 : Nat.card P = 5
    · have hp_eq5 : p = 5 := by
        have h1 : p ∣ 5 := by rw [← hP5, hk]; exact dvd_pow_self p (by omega)
        exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h1).resolve_left hp.ne_one
      have ht4 : t = 4 := by
        rw [hp_eq5] at hK_dvd
        have hdiv : t ∣ 4 := hK_dvd
        have hle : t ≤ 4 := Nat.le_of_dvd (by decide) hdiv
        have ht_ne3 : t ≠ 3 := fun h3 ↦ by rw [h3] at hdiv; exact absurd hdiv (by decide)
        omega
      have hψP5 : Nat.cyclicElementOrderSum (Nat.card P) = 21 := by
        rw [hP5]; simpa using (by decide : Nat.Prime 5).cyclicElementOrderSum_pow 1
      have hψt4 : Nat.cyclicElementOrderSum t = 11 := by
        rw [ht4, show (4 : ℕ) = 2 ^ 2 from rfl, Nat.prime_two.cyclicElementOrderSum_pow 2]; norm_num
      have hα_val : α = 5 / 21 := by dsimp [α]; rw [hψP5, hP5]; norm_num
      have hβ_le_11 : β ≤ 1 / 11 := by rw [hψt4] at hβ_le; exact_mod_cast hβ_le
      have hG_le : Group.normalizedElementOrderSum G ≤ 71 / 231 := by
        rw [heq2]
        nlinarith [mul_le_mul_of_nonneg_left hψK_le1 (mul_nonneg (sub_nonneg.mpr hα_le1) hβ_pos.le),
          mul_le_mul_of_nonneg_left hψH_le1 hα_pos.le]
      linarith
    · have hP7 : 7 ≤ Nat.card P := by
        have hP6 : Nat.card P ≠ 6 := fun h6 ↦ by
          have hdvd : p ∣ 6 := by rw [← h6, hk]; exact dvd_pow_self p (by omega)
          have hle6 := Nat.le_of_dvd (by decide) hdvd
          have hp5' : p = 5 := by have hp6 : p ≠ 6 := fun h4 ↦ absurd (h4 ▸ hp) (by decide); omega
          have hk1 : k = 1 := by
            by_contra hkne
            have hpow25 : 5 ^ 2 ≤ p ^ k := by
              rw [hp5']; exact Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [hk, hk1, pow_one, hp5'] at h6; omega
        omega
      have htot6 : 6 ≤ (Nat.card P).totient := by
        rw [hk, Nat.totient_prime_pow hp hk_pos]
        by_cases hp5_eq : p = 5
        · subst hp5_eq
          have hk2 : 2 ≤ k := by
            by_contra hklt; rw [hk, (by omega : k = 1), pow_one] at hP7; omega
          have hpow5 : 5 ≤ 5 ^ (k - 1) := Nat.le_self_pow (by omega) 5
          have : 4 ≤ 5 - 1 := by decide
          nlinarith
        · have hp6 : p ≠ 6 := fun h6 ↦ absurd (h6 ▸ hp) (by decide)
          have hpm1 : 6 ≤ p - 1 := by omega
          have hpow1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
          nlinarith
      have hα_le_6 : α ≤ 1 / 6 := by
        have hle6 : Nat.card P * 6 ≤ Nat.cyclicElementOrderSum (Nat.card P) :=
          le_trans (Nat.mul_le_mul_left _ htot6) (mul_totient_le_cyclicElementOrderSum Nat.card_pos)
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
          (by norm_num : (0 : ℚ) < 6)]
        exact_mod_cast (by linarith : Nat.card P * 6 ≤ 1 * Nat.cyclicElementOrderSum (Nat.card P))
      have hG_le : Group.normalizedElementOrderSum G ≤ 2 / 7 := by
        rw [heq2]
        have h1 : (1 - α) * β * Group.normalizedElementOrderSum K ≤ (1 - α) * (1 / 7) := by
          have := mul_le_mul_of_nonneg_left hψK_le1 (mul_nonneg (sub_nonneg.mpr hα_le1) hβ_pos.le)
          nlinarith
        have h2 : α * Group.normalizedElementOrderSum H ≤ α := by nlinarith
        linarith
      linarith
  have hK_cyc : IsCyclic K := by
    by_contra hK_nc
    have hH_nc : ¬ IsCyclic H := fun _ ↦ hK_nc inferInstance
    have hK_le711 : Group.normalizedElementOrderSum K ≤ 7 / 11 :=
      Group.normalizedElementOrderSum_le_seven_div_eleven hK_nc
    have hH_le711 : Group.normalizedElementOrderSum H ≤ 7 / 11 :=
      Group.normalizedElementOrderSum_le_seven_div_eleven hH_nc
    have hβ_le_3 : β ≤ 1 / 3 := by
      have hψ2 : Nat.cyclicElementOrderSum t = 3 := by rw [ht2, Nat.cyclicElementOrderSum_two]
      rw [hψ2] at hβ_le; exact_mod_cast hβ_le
    by_cases hP3 : Nat.card P = 3
    · have hp_eq3 : p = 3 := by
        have h1 : p ∣ 3 := by rw [← hP3, hk]; exact dvd_pow_self p (by omega)
        exact ((Nat.dvd_prime Nat.prime_three).mp h1).resolve_left hp.ne_one
      have hH_pg : IsPGroup 2 H := by
        rw [IsPGroup.iff_card]
        by_cases hH1 : Nat.card H = 1
        · exact ⟨0, by rw [hH1, pow_zero]⟩
        · have hH_pf : (Nat.card H).primeFactors ⊆ {2} := fun q hq ↦ by
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hqdvd := Nat.dvd_of_mem_primeFactors hq
            have hq_le : q ≤ p := hp_max ▸ Nat.le_maxPrimeFac Nat.card_pos.ne' hqp
              (dvd_trans hqdvd (Subgroup.card_subgroup_dvd_card H))
            have hq_ne3 : q ≠ 3 := fun hq3 ↦ by
              have h1 : 3 ∣ Nat.gcd p (Nat.card H) :=
                Nat.dvd_gcd (hp_eq3 ▸ dvd_rfl) (hq3 ▸ hqdvd)
              rw [hcop_H.gcd_eq_one] at h1; omega
            have := hqp.two_le; rw [Finset.mem_singleton]; omega
          have hH_pf_eq : (Nat.card H).primeFactors = {2} := by
            refine Finset.Subset.antisymm hH_pf fun q hq ↦ ?_
            rw [Finset.mem_singleton.mp hq]
            have h2dvd : 2 ∣ Nat.card H := by
              have hlag := K.card_mul_index; dsimp only [t] at ht2; rw [ht2] at hlag
              exact ⟨Nat.card K, by linarith⟩
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, Nat.card_pos.ne'⟩
          refine ⟨(Nat.card H).factorization 2, ?_⟩
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt Nat.card_pos),
            hH_pf_eq, Finset.prod_singleton]
      have h3cop : (3 : ℕ).Coprime (Nat.card H) := hp_eq3 ▸ hcop_H
      subst hp_eq3
      linarith [elementOrderSum_two_pow_sub_case P hP3 hcompl ht2 hK_nc h3cop hH_pg]
    · have hp_ge3 : 3 ≤ p := hp_gt2
      have hP5 : 5 ≤ Nat.card P := by
        have hP_ge3 : 3 ≤ Nat.card P := le_trans hp_ge3 (hk ▸ Nat.le_self_pow (by omega) p)
        have hP4 : Nat.card P ≠ 4 := fun h4 ↦ by
          have hdvd : p ∣ 4 := by rw [← h4, hk]; exact dvd_pow_self p (by omega)
          have hle4 := Nat.le_of_dvd (by decide) hdvd
          have hp3 : p = 3 := by
            have h2 : p ≠ 4 := fun h4' ↦ absurd (h4' ▸ hp) (by decide); omega
          rw [hp3] at hdvd; exact absurd hdvd (by decide)
        omega
      have htot4 : 4 ≤ (Nat.card P).totient := by
        rw [hk, Nat.totient_prime_pow hp hk_pos]
        by_cases hp3_eq : p = 3
        · subst hp3_eq
          have hk2 : 2 ≤ k := by
            by_contra hklt; rw [hk, (by omega : k = 1), pow_one] at hP5; omega
          have hpow3 : 3 ≤ 3 ^ (k - 1) := Nat.le_self_pow (by omega) 3
          have : 2 ≤ 3 - 1 := by decide
          nlinarith
        · have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
          have hpm1 : 4 ≤ p - 1 := by omega
          have hpow1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
          nlinarith
      have hα_le_4 : α ≤ 1 / 4 := by
        have hle4 : Nat.card P * 4 ≤ Nat.cyclicElementOrderSum (Nat.card P) :=
          le_trans (Nat.mul_le_mul_left _ htot4) (mul_totient_le_cyclicElementOrderSum Nat.card_pos)
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))
          (by norm_num : (0 : ℚ) < 4)]
        exact_mod_cast (by linarith : Nat.card P * 4 ≤ 1 * Nat.cyclicElementOrderSum (Nat.card P))
      have hG_le : Group.normalizedElementOrderSum G ≤ 7 / 22 := by
        rw [heq2]
        have h1 : (1 - α) * β * Group.normalizedElementOrderSum K ≤
            (1 - α) * (1 / 3) * (7 / 11) := by
          have h1a : (1 - α) * β ≤ (1 - α) * (1 / 3) :=
            mul_le_mul_of_nonneg_left hβ_le_3 (sub_nonneg.mpr hα_le1)
          exact mul_le_mul h1a hK_le711 hψK_pos.le
            (mul_nonneg (sub_nonneg.mpr hα_le1) (by norm_num))
        have h2 : α * Group.normalizedElementOrderSum H ≤ α * (7 / 11) :=
          mul_le_mul_of_nonneg_left hH_le711 hα_pos.le
        linarith
      linarith
  let K' : Subgroup G := K.map H.subtype
  let C : Subgroup G := (P : Subgroup G) ⊔ K'
  have hK'_le_H : K' ≤ H := Subgroup.map_subtype_le K
  have hK'_cyc : IsCyclic K' :=
    isCyclic_of_surjective (H.subtype.subgroupMap K) (H.subtype.subgroupMap_surjective K)
  have hK'_card : Nat.card K' = Nat.card K :=
    Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).symm.toEquiv
  have hdisj_PK' : Disjoint (P : Subgroup G) K' := hcompl.disjoint.mono_right hK'_le_H
  have hC_card : Nat.card C = Nat.card P * Nat.card K := by
    rw [card_sup_of_normal_disjoint_ns (P : Subgroup G) K' hdisj_PK', hK'_card]
  have hC_idx : C.index = 2 := by
    have h1 := C.card_mul_index; dsimp only [t] at ht2
    have h2 : Nat.card K * 2 = Nat.card H := by simpa [ht2] using K.card_mul_index
    have h3 : Nat.card (P : Subgroup G) * Nat.card H = Nat.card G := hcompl.card_mul_card
    rw [← h3, ← h2, ← mul_assoc, ← hC_card] at h1
    exact Nat.mul_left_cancel Nat.card_pos h1
  have hcomm_PK' : ∀ (x : P) (y : K'), (x : G) * (y : G) = (y : G) * (x : G) := by
    rintro x ⟨_, k, hkK, rfl⟩
    exact (hkK : (k : G) ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) x.1 x.2
  let φ : P × K' →* C :=
    { toFun := fun xy ↦ ⟨(xy.1 : G) * (xy.2 : G),
        C.mul_mem (Subgroup.mem_sup_left xy.1.2) (Subgroup.mem_sup_right xy.2.2)⟩
      map_one' := Subtype.ext (one_mul 1)
      map_mul' := fun x y ↦ Subtype.ext (by
        change (x.1 : G) * (y.1 : G) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        have hc := hcomm_PK' y.1 x.2
        rw [mul_assoc (x.1 : G), ← mul_assoc (y.1 : G), hc, mul_assoc (x.2 : G), ← mul_assoc]) }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hval : (x.1 : G) * (x.2 : G) = (y.1 : G) * (y.2 : G) := congrArg Subtype.val hxy
    have heq : (y.1 : G)⁻¹ * (x.1 : G) = (y.2 : G) * (x.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hval]; group
    have hinf : (y.1 : G)⁻¹ * (x.1 : G) ∈ (P : Subgroup G) ⊓ K' :=
      ⟨(P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem y.1.2) x.1.2,
        heq ▸ K'.mul_mem y.2.2 (K'.inv_mem x.2.2)⟩
    have hbot : (y.1 : G)⁻¹ * (x.1 : G) = 1 :=
      Subgroup.mem_bot.mp ((disjoint_iff.mp hdisj_PK') ▸ hinf)
    have h1 : x.1 = y.1 := Subtype.ext (inv_mul_eq_one.mp hbot).symm
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel (h1 ▸ hval)))
  let _ := Fintype.ofFinite (P × K'); let _ := Fintype.ofFinite C
  let eC : P × K' ≃* C := MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hK'_card,
        hC_card]⟩)
  have hcop_PK' : (Nat.card P).Coprime (Nat.card K') :=
    hk ▸ hK'_card ▸ (hcop_H.coprime_dvd_right (Subgroup.card_subgroup_dvd_card K)).pow_left k
  obtain ⟨gP, hgP⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic P›
  obtain ⟨gK, hgK⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hK'_cyc
  have hPK'_cyc : IsCyclic (P × K') := isCyclic_iff_exists_orderOf_eq_natCard.mpr
    ⟨(gP, gK), by rw [Prod.orderOf_mk, hgP, hgK, hcop_PK'.lcm_eq_mul, Nat.card_prod]⟩
  exact ⟨C, isCyclic_of_surjective eC.toMonoidHom eC.surjective, hC_idx⟩

/-- **Proposition 2** (`\label{Prop2}`, `Largesum.tex:360-363`): if $G$ is a finite group with a
cyclic, normal, non-central Sylow $p$-subgroup for the largest prime divisor $p$ of $|G|$, and
$\psi'(G) > 97/301$, then $G$ contains a cyclic subgroup of index $2$. -/
theorem prop2_exists_isCyclic_index_two {G : Type*} [Group G] [Finite G]
    (P : Sylow (Nat.card G).maxPrimeFac G) [IsCyclic P] [(P : Subgroup G).Normal]
    (hPZ : ¬ (P : Subgroup G) ≤ Subgroup.center G)
    (hpsi : 97 / 301 < Group.normalizedElementOrderSum G) :
    ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2 := by
  have hP_gt1 : 1 < Nat.card P := by
    by_contra hle
    have hP_bot : (P : Subgroup G) = ⊥ :=
      (Subgroup.eq_bot_iff_card _).mpr (by have := Nat.card_pos (α := P); omega)
    exact hPZ fun x hx ↦ by
      rw [hP_bot, Subgroup.mem_bot] at hx
      exact hx ▸ (Subgroup.center G).one_mem
  have hn_gt1 : 1 < Nat.card G :=
    lt_of_lt_of_le hP_gt1 (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _))
  exact prop2_aux (Nat.prime_maxPrimeFac_of_one_lt hn_gt1) rfl P hPZ hP_gt1 hpsi

end PropositionTwo

end Papers.arxiv_2610_27846
