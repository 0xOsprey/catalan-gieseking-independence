module

public import OAI.NumberTheory.Transcendence.Grand.JointActor
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Independence
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Orbit
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lead
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs
public import OAI.NumberTheory.Transcendence.Proofs.HoffmanBasis
public import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Grand

open Complex IntermediateField Matrix Arith.Local
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.Curves.Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor

/-! ## `IA` inversion, `g`-conjugation, and `V_joint` cyclotomic annihilation -/

section IAOperations

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable {a : Actor A Γ}

theorem IA_inv {d : ℕ} {s : Γ} (hs : a.IA d s) : a.IA d s⁻¹ := by
  have ht := Actor.translate_top (a := a) (ρ := .id ℤ_[2]) hs.ker hs.ord s⁻¹
  rw [mul_inv_cancel, Actor.Δ_one, zero_sub] at ht
  have hχ : a.χ s⁻¹ = 1 := by
    have hmul : a.χ s * a.χ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rwa [hs.ker, one_mul] at hmul
  refine ⟨hχ, ?_⟩
  intro w hw
  have h0 := ht w (Nat.lt_trans hw (Nat.lt_succ_self d))
  simp only [Series.neg_apply, Series.sub_apply] at h0
  have hs0 : a.delta s w = 0 := hs.ord w hw
  change -(a.delta s⁻¹ w) - a.delta s w = 0 at h0
  rw [hs0, sub_zero, neg_eq_zero] at h0
  exact h0

theorem IA_inv_apply {d : ℕ} {s : Γ} (hs : a.IA d s)
    {w : List Bool} (hw : w.length ≤ d) :
    a.delta s⁻¹ w = -a.delta s w := by
  have ht := Actor.translate_top (a := a) (ρ := .id ℤ_[2]) hs.ker hs.ord s⁻¹
  rw [mul_inv_cancel, Actor.Δ_one, zero_sub] at ht
  have h0 := ht w (Nat.lt_succ_of_le hw)
  simp only [Series.neg_apply, Series.sub_apply] at h0
  change -(a.delta s⁻¹ w) - a.delta s w = 0 at h0
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp h0)

theorem IA_conj_g {d : ℕ} {s : Γ} (hs : a.IA d s) :
    a.IA d (a.g * s * a.g⁻¹) := by
  have hχ : a.χ (a.g * s) = a.χ a.g := by rw [map_mul, hs.ker, mul_one]
  have hord : (a.delta (a.g * s) - a.delta a.g).OrderGE d := by
    rw [Actor.extend_right]
    exact (hs.ord.alg _ (a.augAct _ a.g)).mul_left _
  rw [← div_eq_mul_inv]
  exact ⟨Actor.χ_div hχ, Actor.reflect hχ hord⟩

theorem IA_conj_g_apply {d : ℕ} {s : Γ} (hs : a.IA d s)
    {w : List Bool} (hw : w.length ≤ d) :
    a.delta (a.g * s * a.g⁻¹) w = 5 ^ w.length * a.delta s w := by
  let u := a.g * s * a.g⁻¹
  have hu : a.IA d u := IA_conj_g hs
  have ht := Actor.translate_top (a := a) (ρ := .id ℤ_[2]) hu.ker hu.ord a.g
  have hug : u * a.g = a.g * s := by simp [u, mul_assoc]
  rw [hug] at ht
  have hagree := Actor.agree ht (Nat.lt_succ_of_le hw)
  simp only [Series.sub_apply] at hagree
  have hgs : (a.delta (a.g * s) - a.delta a.g) w = 5 ^ w.length * a.delta s w := by
    rw [Actor.extend_right]
    exact Actor.leading_apply (a.augAct _ _) 5 (a.act_g_leading _) hs.ord (by simp) hw
  rw [Series.sub_apply] at hgs
  exact hagree.symm.trans hgs

theorem IA_conj_g_pow6 {d : ℕ} {s : Γ} (hs : a.IA d s) :
    a.IA d (a.g ^ 6 * s * (a.g ^ 6)⁻¹) ∧
      ∀ {w : List Bool}, w.length ≤ d →
        a.delta (a.g ^ 6 * s * (a.g ^ 6)⁻¹) w = (5 ^ 6 : ℤ_[2]) ^ w.length * a.delta s w := by
  have step : ∀ (n : ℕ) {t : Γ} (ht : a.IA d t),
      a.IA d (a.g ^ n * t * (a.g ^ n)⁻¹) ∧
        ∀ {w : List Bool}, w.length ≤ d →
          a.delta (a.g ^ n * t * (a.g ^ n)⁻¹) w = (5 ^ n : ℤ_[2]) ^ w.length * a.delta t w := by
    intro n
    induction n with
    | zero =>
      intro t ht
      refine ⟨by simpa using ht, fun {w} _ => by simp⟩
    | succ k ih =>
      intro t ht
      obtain ⟨h1, h1_app⟩ := ih ht
      have h2 := IA_conj_g h1
      have heq : a.g ^ (k + 1) * t * (a.g ^ (k + 1))⁻¹ =
          a.g * (a.g ^ k * t * (a.g ^ k)⁻¹) * a.g⁻¹ := by
        rw [pow_succ', _root_.mul_inv_rev]
        group
      refine ⟨heq ▸ h2, fun {w} hw => ?_⟩
      rw [heq, IA_conj_g_apply h1 hw, h1_app hw, pow_succ', mul_pow, mul_assoc]
  exact step 6 hs

end IAOperations

def conjActor : JointHoffmanActor := mkJointHoffmanActor

def K_V (jact : JointHoffmanActor) : Subgroup (GK Gieseking.K0) where
  carrier := {t : GK Gieseking.K0 | jact.a.χ (toGamma t) = 1 ∧ Joint.V_joint.galC two t = 1}
  one_mem' := ⟨by simp [map_one], by simp [map_one]⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨by dsimp [toGamma]; rw [map_mul, map_mul, ha.1, hb.1, mul_one],
     by rw [map_mul, ha.2, hb.2, mul_one]⟩
  inv_mem' := fun {a} ha =>
    ⟨by have hmul : jact.a.χ (toGamma a⁻¹) * jact.a.χ (toGamma a) = 1 := by
          dsimp [toGamma]
          rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
        rwa [ha.1, mul_one] at hmul,
     by rw [map_inv, ha.2, inv_one]⟩

private def lam6 : ℕ := 5 ^ 6

private lemma lam6_cast_eq : (lam6 : ℤ_[2]) = 15625 := by
  unfold lam6; norm_num

private lemma lam6_sq_cast_eq : ((lam6 ^ 2 : ℕ) : ℤ_[2]) = 15625 ^ 2 := by
  unfold lam6; norm_num

theorem IA_annihilate (jact : JointHoffmanActor) {d : ℕ} {s : Gamma}
    (hs : jact.a.IA d s) :
    ∃ s₂ : K_V jact,
      jact.a.IA d (toGamma s₂.1) ∧
      ∀ {w : List Bool}, w.length ≤ d →
        jact.a.delta (toGamma s₂.1) w =
          ((15625 : ℤ_[2]) ^ w.length - 15625 ^ 2) * ((15625 : ℤ_[2]) ^ w.length - 15625) *
            (6 * jact.a.delta s w) := by
  let a := jact.a
  let g₀ : Gamma := a.g ^ 6
  let s₀ : Gamma := s ^ 6
  have hg₀_mem : g₀.val ∈ GK Gieseking.K0 := by
    change (a.g.val ^ 6) ∈ GK Gieseking.K0
    exact pow_six_mem_GK_Gieseking a.g.val
  have hs₀_mem : s₀.val ∈ GK Gieseking.K0 := by
    change (s.val ^ 6) ∈ GK Gieseking.K0
    exact pow_six_mem_GK_Gieseking s.val
  let g₀K : GK Gieseking.K0 := ⟨g₀.val, hg₀_mem⟩
  let s₀K : GK Gieseking.K0 := ⟨s₀.val, hs₀_mem⟩
  have hg₀_cyc : (Arith.Local.cycQ 2 g₀K.val).val = (lam6 : ℤ_[2]) := by
    have hχ : a.χ a.g = 5 := a.χ_g
    have hcyc : cyclo a.g = 5 := jact.chi_eq ▸ hχ
    change (Arith.Local.cycQ 2 (a.g.val ^ 6)).val = (lam6 : ℤ_[2])
    rw [map_pow, Units.val_pow_eq_pow_val]
    have h1 : (Arith.Local.cycQ 2 a.g.val).val = 5 := hcyc
    rw [h1, lam6_cast_eq]
    norm_num
  have hs₀_cyc : (Arith.Local.cycQ 2 s₀K.val).val = 1 := by
    have hχ : a.χ s = 1 := hs.ker
    have hcyc : cyclo s = 1 := jact.chi_eq ▸ hχ
    change (Arith.Local.cycQ 2 (s.val ^ 6)).val = 1
    rw [map_pow, Units.val_pow_eq_pow_val]
    have h1 : (Arith.Local.cycQ 2 s.val).val = 1 := hcyc
    rw [h1, one_pow]
  have h5 : IsUnit ((5 : ℕ) : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  have hlam6_unit : IsUnit (lam6 : ℤ_[2]) := by
    rw [show (lam6 : ℤ_[2]) = ((5 ^ 6 : ℕ) : ℤ_[2]) from rfl, Nat.cast_pow]
    exact h5.pow 6
  let s₁K : GK Gieseking.K0 := g₀K * s₀K * g₀K⁻¹ * (s₀K⁻¹) ^ lam6
  let s₂K : GK Gieseking.K0 := g₀K * s₁K * g₀K⁻¹ * (s₁K⁻¹) ^ (lam6 ^ 2)
  have hV : Joint.V_joint.galC two s₂K = 1 :=
    V_joint_galC_annihilate lam6 hlam6_unit g₀K s₀K hg₀_cyc hs₀_cyc
  let s₁ : Gamma := toGamma s₁K
  let s₂ : Gamma := toGamma s₂K
  have hs₀_ia : a.IA d s₀ := hs.pow 6
  have hs₀_app : ∀ {w : List Bool}, w.length ≤ d → a.delta s₀ w = 6 * a.delta s w := by
    intro w hw; simpa [s₀] using hs.pow_apply 6 hw
  have hconj0 := IA_conj_g_pow6 hs₀_ia
  have hs₀_inv : a.IA d s₀⁻¹ := IA_inv hs₀_ia
  have hs₀_inv_pow : a.IA d ((s₀⁻¹) ^ lam6) := hs₀_inv.pow lam6
  have hs₁_eq : s₁ = (g₀ * s₀ * g₀⁻¹) * ((s₀⁻¹) ^ lam6) := by
    ext1; rfl
  have hs₁_ia : a.IA d s₁ := hs₁_eq ▸ hconj0.1.mul hs₀_inv_pow
  have hs₁_app : ∀ {w : List Bool}, w.length ≤ d →
      a.delta s₁ w = ((15625 : ℤ_[2]) ^ w.length - 15625) * (6 * a.delta s w) := by
    intro w hw
    rw [hs₁_eq, hconj0.1.mul_apply _ hw, hs₀_inv.pow_apply lam6 hw,
      IA_inv_apply hs₀_ia hw, hconj0.2 hw, hs₀_app hw, lam6_cast_eq]
    have h56 : (5 : ℤ_[2]) ^ 6 = 15625 := by norm_num
    rw [h56]
    ring
  have hconj1 := IA_conj_g_pow6 hs₁_ia
  have hs₁_inv : a.IA d s₁⁻¹ := IA_inv hs₁_ia
  have hs₁_inv_pow : a.IA d ((s₁⁻¹) ^ (lam6 ^ 2)) := hs₁_inv.pow (lam6 ^ 2)
  have hs₂_eq : s₂ = (g₀ * s₁ * g₀⁻¹) * ((s₁⁻¹) ^ (lam6 ^ 2)) := by
    ext1; rfl
  have hs₂_ia : a.IA d s₂ := hs₂_eq ▸ hconj1.1.mul hs₁_inv_pow
  refine ⟨⟨s₂K, hs₂_ia.ker, hV⟩, hs₂_ia, fun {w} hw => ?_⟩
  change a.delta s₂ w =
    ((15625 : ℤ_[2]) ^ w.length - 15625 ^ 2) * ((15625 : ℤ_[2]) ^ w.length - 15625) *
      (6 * a.delta s w)
  rw [hs₂_eq, hconj1.1.mul_apply _ hw, hs₁_inv.pow_apply (lam6 ^ 2) hw,
    IA_inv_apply hs₁_ia hw, hconj1.2 hw, hs₁_app hw, lam6_sq_cast_eq]
  have h56 : (5 : ℤ_[2]) ^ 6 = 15625 := by norm_num
  rw [h56]
  ring

private lemma annihilator_mult_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    ((15625 : ℤ_[2]) ^ n - 15625 ^ 2) * ((15625 : ℤ_[2]) ^ n - 15625) * 6 ≠ 0 := by
  have h1 : (15625 : ℤ_[2]) ^ n - 15625 ^ 2 ≠ 0 := by
    intro h
    have heq : ((15625 ^ n : ℕ) : ℤ_[2]) = ((15625 ^ 2 : ℕ) : ℤ_[2]) := by
      push_cast; exact sub_eq_zero.mp h
    have hnat : 15625 ^ n = 15625 ^ 2 := Nat.cast_injective heq
    have hlt : 15625 ^ 2 < 15625 ^ n := pow_lt_pow_right₀ (by decide : 1 < 15625) (by omega)
    omega
  have h2 : (15625 : ℤ_[2]) ^ n - 15625 ≠ 0 := by
    intro h
    have heq : ((15625 ^ n : ℕ) : ℤ_[2]) = ((15625 : ℕ) : ℤ_[2]) := by
      push_cast; exact sub_eq_zero.mp h
    have hnat : 15625 ^ n = 15625 := Nat.cast_injective heq
    have hlt : 15625 < 15625 ^ n := by
      simpa using pow_lt_pow_right₀ (by decide : 1 < 15625) (by omega : 1 < n)
    omega
  exact mul_ne_zero (mul_ne_zero h1 h2) (by norm_num)

/-! ## Joint Richness on `K_V` and Peeling Induction -/

def RichKV (jact : JointHoffmanActor) (l : Ly) : Prop :=
  ∀ t : K_V jact, {z : ℂ | ∃ u : K_V jact,
    jact.a.Z (toGamma u.1) (modified l) = z ∧
    ∀ j : Ly, degLy j ≤ degLy l → j ≠ l →
      jact.a.Z (toGamma u.1) (modified j) = jact.a.Z (toGamma t.1) (modified j)}.Infinite

private theorem not_several_oneThree {l : Ly} (h : ¬Several l) (hl : 3 ≤ degLy l) :
    ∃ k, l = oneThree k := by
  rcases l.2.cases with he | ⟨k, he⟩ | he
  · simp [degLy, he] at hl
  · exact ⟨k, Subtype.ext he⟩
  · exact (h he).elim

private theorem few_unique_ly {l j : Ly} (he : degLy j = degLy l) (h : 3 ≤ degLy l)
    (hj : ¬Several j) (hl : ¬Several l) : j = l := by
  obtain ⟨k, rfl⟩ := not_several_oneThree hl h
  obtain ⟨m, rfl⟩ := not_several_oneThree hj (by rwa [he])
  simp at he
  rw [he]

private theorem richKV_shift (jact : JointHoffmanActor) {l : Ly}
    {s : K_V jact} (hs : jact.a.IA (degLy l) (toGamma s.1))
    (hne : jact.a.delta (toGamma s.1) (modified l) ≠ 0)
    (hz : ∀ j, degLy j = degLy l → j ≠ l → jact.a.delta (toGamma s.1) (modified j) = 0) :
    RichKV jact l := by
  intro t
  let f : ℕ → ℂ := fun k => jact.a.Z (toGamma (s ^ k * t).1) (modified l)
  have hi : Function.Injective f := by
    intro k m h
    dsimp [f] at h
    have hpow (r : ℕ) : toGamma (s ^ r * t).1 = (toGamma s.1) ^ r * toGamma t.1 := by
      simp [map_mul, map_pow]
    change jact.a.Z (toGamma (s ^ k * t).1) (modified l) =
      jact.a.Z (toGamma (s ^ m * t).1) (modified l) at h
    rw [hpow k, hpow m, (hs.pow k).translate_Z (toGamma t.1) (modified_length l).le,
      (hs.pow m).translate_Z (toGamma t.1) (modified_length l).le,
      add_right_inj, mul_right_inj' (pow_ne_zero _ period_ne),
      hs.pow_apply k (modified_length l).le, hs.pow_apply m (modified_length l).le] at h
    exact_mod_cast mul_right_cancel₀ hne (jact.a.injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨s ^ k * t, rfl, fun j hj hjl => ?_⟩
  have hpow : toGamma (s ^ k * t).1 = (toGamma s.1) ^ k * toGamma t.1 := by
    simp [map_mul, map_pow]
  rw [hpow]
  rcases hj.lt_or_eq with lt | eq
  · exact (hs.pow k).fixed (toGamma t.1) ((modified_length j).trans_lt lt)
  · have hw := ((modified_length j).trans eq).le
    rw [(hs.pow k).translate_Z (toGamma t.1) hw, hs.pow_apply k hw, hz j eq hjl]
    simp

theorem richKV_of_ge_three (jact : JointHoffmanActor) (l : Ly) (hl : 3 ≤ degLy l) :
    RichKV jact l := by
  have hbase : ∃ s₀ : Gamma, jact.a.IA (degLy l) s₀ ∧
      jact.a.delta s₀ (modified l) ≠ 0 ∧
      ∀ j, degLy j = degLy l → j ≠ l → jact.a.delta s₀ (modified j) = 0 := by
    by_cases hm : Several l
    · obtain ⟨s, hs, hf, he⟩ := (jact.a.layer _ hl).1.liftSeveral hl (fun j => if j = l then 1 else 0)
      refine ⟨s, hs, ?_, ?_⟩
      · rw [modified_several hm]
        change jact.a.delta s (ordinary l) ≠ 0
        rw [he l rfl hm, ite_eq_left rfl]
        exact one_ne_zero
      · intro j hj hne
        by_cases h : Several j
        · rw [modified_several h]
          exact (he j hj h).trans (ite_eq_right hne)
        · rw [modified_single h, hj]
          exact hf
    · have ho : Odd (degLy l) := by
        obtain ⟨k, e⟩ := not_several_oneThree hm hl
        rw [e, degLy_oneThree]
        exact ⟨k + 1, by omega⟩
      obtain ⟨s, hs, hmoves⟩ := jact.a.nonflat (by omega) ho
      obtain ⟨t, ht, hf, he⟩ :=
        (jact.a.layer _ hl).1.liftSeveral hl (fun j => -jact.a.delta s (ordinary j))
      refine ⟨t * s, ht.mul hs, ?_, ?_⟩
      · rw [ht.mul_apply s (modified_length _).le, modified_single hm, hf, add_zero]
        exact hmoves
      · intro j hj hne
        have hjm : Several j := by
          by_contra h
          exact hne (few_unique_ly hj hl h hm)
        rw [ht.mul_apply s ((modified_length _).trans hj).le, modified_several hjm]
        change jact.a.delta s (ordinary j) + jact.a.delta t (ordinary j) = _
        rw [he j hj hjm, add_neg_cancel]
  obtain ⟨s₀, hs₀, hne₀, hz₀⟩ := hbase
  obtain ⟨s₂, hs₂, hdelta⟩ := IA_annihilate jact hs₀
  have hlen : (modified l).length = degLy l := modified_length l
  have hmult := annihilator_mult_ne_zero (hlen.symm ▸ hl)
  refine richKV_shift jact hs₂ ?_ ?_
  · rw [hdelta hlen.le, hlen, ← mul_assoc]
    exact mul_ne_zero (by simpa [hlen] using hmult) hne₀
  · intro j hj hne
    have hjlen : (modified j).length = degLy l := (modified_length j).trans hj
    rw [hdelta hjlen.le, hz₀ j hj hne, mul_zero, mul_zero]

abbrev Ly3 : Type := {l : Ly // 3 ≤ degLy l}

abbrev c4Vec : Fin 4 → ℂ :=
  ![(Real.pi : ℂ), (Real.log 2 : ℂ),
    (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]

private lemma release_sum {I : Type*} [DecidableEq I]
    (p : MvPolynomial (Fin 4 ⊕ I) ℚ) (x : I → ℂ) (i : I) (z : ℂ)
    (h : {t : ℂ | MvPolynomial.aeval (Sum.elim c4Vec (Function.update x i t)) p = z}.Infinite) :
    MvPolynomial.aeval (Sum.elim c4Vec x) p = z := by
  let y : Fin 4 ⊕ I → Polynomial ℂ :=
    Function.update (fun j => Polynomial.C (Sum.elim c4Vec x j)) (Sum.inr i) Polynomial.X
  have ev (t : ℂ) :
      (MvPolynomial.aeval y p).eval t =
        MvPolynomial.aeval (Sum.elim c4Vec (Function.update x i t)) p := by
    let F : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval t).restrictScalars ℚ
    change F (MvPolynomial.aeval y p) = _
    rw [MvPolynomial.comp_aeval_apply]
    have hfun : (fun j => F (y j)) = Sum.elim c4Vec (Function.update x i t) := by
      funext j
      rcases j with a | b
      · simp [y, F]
      · by_cases hb : b = i
        · subst b; simp [y, F]
        · simp [y, F, hb]
    rw [hfun]
  have e : MvPolynomial.aeval y p = Polynomial.C z := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [ev, Polynomial.eval_C]
  have hx := ev (x i)
  rwa [e, Polynomial.eval_C, Function.update_eq_self, eq_comm] at hx

private lemma peel_ly3 (jact : JointHoffmanActor)
    (p : MvPolynomial (Fin 4 ⊕ Ly3) ℚ)
    (hp : MvPolynomial.aeval
      (Sum.elim c4Vec (fun l : Ly3 => associator (modified l.1))) p = 0)
    (x : Ly3 → ℂ) :
    MvPolynomial.aeval (Sum.elim c4Vec x) p = 0 := by
  classical
  let Forced (S : Finset Ly3) : Prop :=
    ∀ (y : Ly3 → ℂ) (t : K_V jact),
      (∀ l ∈ S, y l = jact.a.Z (toGamma t.1) (modified l.1)) →
      MvPolynomial.aeval (Sum.elim c4Vec y) p = 0
  suffices ∀ S : Finset Ly3, Forced S → MvPolynomial.aeval (Sum.elim c4Vec x) p = 0 by
    let S0 : Finset Ly3 := p.vars.preimage Sum.inr (Sum.inr_injective.injOn)
    refine this S0 fun y t hy => ?_
    have hrel : MvPolynomial.aeval
        (Sum.elim c4Vec (fun l : Ly3 => jact.a.Z (toGamma t.1) (modified l.1))) p = 0 := by
      let p' : MvPolynomial (Fin 4 ⊕ List Bool) ℚ :=
        MvPolynomial.rename (Sum.map id (fun l : Ly3 => modified l.1)) p
      have hmap (f : List Bool → ℂ) :
          (Sum.elim c4Vec f) ∘ Sum.map id (fun l : Ly3 => modified l.1) =
            Sum.elim c4Vec (fun l : Ly3 => f (modified l.1)) := by
        ext (i | l) <;> rfl
      have hp' : MvPolynomial.aeval (Sum.elim c4Vec associator) p' = 0 := by
        dsimp [p']
        rw [MvPolynomial.aeval_rename, hmap]
        exact hp
      have htr := jact.Z_joint_rel t.1 t.2.2 t.2.1 p' hp'
      dsimp [p'] at htr
      rw [MvPolynomial.aeval_rename, hmap] at htr
      exact htr
    rw [← hrel]
    refine MvPolynomial.eval₂Hom_congr' rfl (fun j hj _ => ?_) rfl
    rcases j with a | l
    · rfl
    · exact hy l (Finset.mem_preimage.mpr hj)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    rcases S.eq_empty_or_nonempty with rfl | he
    · exact hf x 1 (by simp)
    obtain ⟨i, hiS, hm⟩ := S.exists_max_image (fun l : Ly3 => degLy l.1) he
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    intro y t hy
    apply release_sum p y i 0
    refine (richKV_of_ge_three jact i.1 i.2 t).mono ?_
    rintro z ⟨u, rfl, hu⟩
    refine hf _ u fun j hj => ?_
    by_cases hji : j = i
    · subst j; simp
    · have hne_ly : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      rw [Function.update_of_ne hji, hy j (Finset.mem_erase.mpr ⟨hji, hj⟩),
        hu j.1 (hm j hj) hne_ly]

theorem algebraicIndependent_Q_pi_log2_catalan_gieseking_lyndonMZV :
    AlgebraicIndependent ℚ
      (Sum.elim c4Vec (fun l : Ly3 => associator (modified l.1))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have hpeel : ∀ x : Ly3 → ℂ, MvPolynomial.aeval (Sum.elim c4Vec x) p = 0 :=
    peel_ly3 conjActor p hp
  -- Decompose MvPolynomial (Fin 4 ⊕ Ly3) ℚ into MvPolynomial Ly3 (MvPolynomial (Fin 4) ℚ)
  let e1 : MvPolynomial (Fin 4 ⊕ Ly3) ℚ ≃ₐ[ℚ] MvPolynomial (Ly3 ⊕ Fin 4) ℚ :=
    MvPolynomial.renameEquiv ℚ (Equiv.sumComm (Fin 4) Ly3)
  let e2 : MvPolynomial (Ly3 ⊕ Fin 4) ℚ ≃ₐ[ℚ] MvPolynomial Ly3 (MvPolynomial (Fin 4) ℚ) :=
    MvPolynomial.sumAlgEquiv ℚ Ly3 (Fin 4)
  let P' : MvPolynomial Ly3 (MvPolynomial (Fin 4) ℚ) := e2 (e1 p)
  let ev4 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval c4Vec
  let Q : MvPolynomial Ly3 ℂ := MvPolynomial.mapAlgHom ev4 P'
  have hQ_eval (x : Ly3 → ℂ) : MvPolynomial.aeval x Q = MvPolynomial.aeval (Sum.elim c4Vec x) p := by
    have hΨ : ((MvPolynomial.aeval x).restrictScalars ℚ).comp
        ((MvPolynomial.mapAlgHom ev4).comp (e2.toAlgHom.comp e1.toAlgHom)) =
        MvPolynomial.aeval (Sum.elim c4Vec x) := by
      apply MvPolynomial.algHom_ext
      rintro (i4 | l3) <;> simp [e1, e2, ev4]
    exact DFunLike.congr_fun hΨ p
  have hQ_zero : Q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← MvPolynomial.aeval_eq_eval]
    change MvPolynomial.aeval x Q = 0
    rw [hQ_eval x]
    exact hpeel x
  have hAI4 : AlgebraicIndependent ℚ c4Vec :=
    Joint.algebraicIndependent_pi_log2_catalan_gieseking.restrictScalars
      (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hinj4 := algebraicIndependent_iff_injective_aeval.mp hAI4
  have hP'_zero : P' = 0 := by
    apply MvPolynomial.ext
    intro m
    rw [AddMonoidAlgebra.coeff_zero]
    apply hinj4
    change (ev4.toRingHom) (P'.coeff m) = 0
    have hcoeff := congrArg (fun f : MvPolynomial Ly3 ℂ => f.coeff m) hQ_zero
    change (MvPolynomial.map ev4.toRingHom P').coeff m = 0 at hcoeff
    have hcm : MvPolynomial.coeff m (MvPolynomial.map ev4.toRingHom P') =
        ev4.toRingHom (MvPolynomial.coeff m P') := MvPolynomial.coeff_map ..
    exact hcm.symm.trans hcoeff
  have he : e2 (e1 p) = 0 := hP'_zero
  exact e1.injective (e2.injective (by simpa using he))

/-! ## Headline Theorems over `algebraicClosure ℚ ℂ` -/

/-- **Headline Theorem 1 (Full MZV Lyndon generators + `{π, log 2, G, Cl₂(π/3)}`)**:
Joint algebraic independence over `ℚ̄` of `π`, `log 2`, Catalan's constant `G`,
Gieseking's constant `Cl₂(π/3)`, and all weight `≥ 3` modified Lyndon coordinates. -/
theorem algebraicIndependent_pi_log2_catalan_gieseking_lyndonMZV :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        (fun l : Ly3 => associator (modified l.1))) :=
  algebraicIndependent_Q_pi_log2_catalan_gieseking_lyndonMZV.algebraicClosure

/-- **Headline Theorem 2 (All Hoffman free polynomial generators + `{π, log 2, G, Cl₂(π/3)}`)**:
Joint algebraic independence over `ℚ̄` of `π`, `log 2`, Catalan's constant `G`,
Gieseking's constant `Cl₂(π/3)`, all odd Riemann zeta values `ζ(2n+3)`, and all
multi-three Hoffman Lyndon MZV generators `genS`. -/
theorem algebraicIndependent_pi_log2_catalan_gieseking_hoffmanGenerators :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        (fun x : ℕ ⊕ Multi => generators (some x))) := by
  have hQ : AlgebraicIndependent ℚ
      (Sum.elim c4Vec (fun x : ℕ ⊕ Multi => generators (some x))) := by
    let embIdx : Fin 4 ⊕ (ℕ ⊕ Multi) → Fin 4 ⊕ Ly3 :=
      Sum.map id fun x => ⟨generatorLy (some x), by
        have hw : weight (generatorLy (some x)).1 = generatorsWeight (some x) :=
          weight_generatorLy (some x)
        change 3 ≤ weight (generatorLy (some x)).1
        rw [hw]
        rcases x with n | w
        · simp [generatorsWeight]
        · exact ge_three w.2.1 (by
            intro h
            have hc := w.2.2
            simp [h] at hc)⟩
    have hemb : Function.Injective embIdx := by
      refine Function.Injective.sumMap Function.injective_id ?_
      intro x y hxy
      have hly : generatorLy (some x) = generatorLy (some y) := congrArg Subtype.val hxy
      have := generatorLy_bijective.1 hly
      simpa using this
    have hsub := algebraicIndependent_Q_pi_log2_catalan_gieseking_lyndonMZV.comp embIdx hemb
    apply hsub.replace_singletons
    intro idx
    apply IntermediateField.mem_acl.mp
    apply IntermediateField.le_acl
    rcases idx with i4 | x
    · exact mem_adjoin_simple_self ℚ (c4Vec i4)
    · obtain ⟨c, hc, he⟩ := conjActor.a.kz.generator_eq (some x)
      change associator (modified (generatorLy (some x))) ∈ _
      have heq' : associator (modified (generatorLy (some x))) =
          (c : ℂ)⁻¹ * generators (some x) := by
        rw [he, zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hc), one_mul]
      rw [heq']
      exact mul_mem (inv_mem (intCast_mem _ c)) (mem_adjoin_simple_self ℚ (generators (some x)))
  exact hQ.algebraicClosure

/-- **Headline Theorem 3 (`{π, log 2, G, Cl₂(π/3)}` + ALL odd Riemann zeta values `ζ(3), ζ(5), ζ(7), ...`)**. -/
theorem algebraicIndependent_pi_log2_catalan_gieseking_oddZetas :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        (fun n : ℕ => riemannZeta (2 * n + 3))) := by
  have hinj : Function.Injective (Sum.map (id : Fin 4 → Fin 4) (Sum.inl : ℕ → ℕ ⊕ Multi)) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  have heq :
      (Sum.elim
          ![(Real.pi : ℂ), (Real.log 2 : ℂ),
            (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
          (fun x : ℕ ⊕ Multi => generators (some x)) ∘
        Sum.map (id : Fin 4 → Fin 4) (Sum.inl : ℕ → ℕ ⊕ Multi)) =
      Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)]
        (fun n : ℕ => riemannZeta (2 * n + 3)) := by
    ext (i | n) <;> rfl
  exact heq ▸ algebraicIndependent_pi_log2_catalan_gieseking_hoffmanGenerators.comp _ hinj

private lemma replace_ieseking_oddZetas (c : algebraicClosure ℚ ℂ) (z : ℂ)
    (hrel : (Gieseking.giesekingConstant : ℂ) = (c : ℂ) * z) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ), (Catalan.catalanConstant : ℂ), z]
        (fun n : ℕ => riemannZeta (2 * n + 3))) := by
  apply algebraicIndependent_pi_log2_catalan_gieseking_oddZetas.replace_singletons
  intro idx
  apply IntermediateField.mem_acl.mp
  apply IntermediateField.le_acl
  rcases idx with i4 | n
  · fin_cases i4
    · exact mem_adjoin_simple_self _ _
    · exact mem_adjoin_simple_self _ _
    · exact mem_adjoin_simple_self _ _
    · simp only [Sum.elim_inl] at hrel ⊢
      rw [hrel]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ z)
  · exact mem_adjoin_simple_self _ _

/-- **Headline Theorem 4 (`{π, log 2, L(2, χ₋₄), L(2, χ₋₃), ζ(3), ζ(5), ...}`)**:
Since `Catalan.catalanConstant = L(2, χ₋₄)` and `Cl₂(π/3) = (3√3/4) * L(2, χ₋₃)`. -/
theorem algebraicIndependent_pi_log2_L2chi4_L2chi3_oddZetas :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Gieseking.dirichletL2Chi3 : ℂ)]
        (fun n : ℕ => riemannZeta (2 * n + 3))) := by
  have hint : IsIntegral ℚ ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    have hsq : (((3 * Real.sqrt 3 / 4 : ℝ) : ℂ)) ^ 2 = algebraMap ℚ ℂ (27 / 16) := by
      rw [← Complex.ofReal_pow]
      have hr : (3 * Real.sqrt 3 / 4 : ℝ) ^ 2 = 27 / 16 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hr]
      norm_num
    rw [hsq]
    exact isIntegral_algebraMap
  let c : algebraicClosure ℚ ℂ :=
    ⟨((3 * Real.sqrt 3 / 4 : ℝ) : ℂ), by rw [mem_algebraicClosure_iff]; exact hint.isAlgebraic⟩
  refine replace_ieseking_oddZetas c Gieseking.dirichletL2Chi3 ?_
  have hc : (c : ℂ) = ((3 * Real.sqrt 3 / 4 : ℝ) : ℂ) := rfl
  rw [hc]
  exact_mod_cast Gieseking.giesekingConstant_eq

/-- **Headline Theorem 5 (`{π, log 2, G, Vol(4₁), ζ(3), ζ(5), ...}`)**:
Uniting `π`, `log 2`, Catalan's constant, the hyperbolic volume of the figure-eight
knot complement `Vol(4₁) = 2 * Cl₂(π/3)`, and all odd zeta values. -/
theorem algebraicIndependent_pi_log2_catalan_figureEightVolume_oddZetas :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        ![(Real.pi : ℂ), (Real.log 2 : ℂ),
          (Catalan.catalanConstant : ℂ), (Joint.figureEightVolume : ℂ)]
        (fun n : ℕ => riemannZeta (2 * n + 3))) := by
  let c : algebraicClosure ℚ ℂ := algebraMap ℚ (algebraicClosure ℚ ℂ) (1 / 2)
  refine replace_ieseking_oddZetas c Joint.figureEightVolume ?_
  have hc : (c : ℂ) = (1 / 2 : ℂ) := by
    change algebraMap (algebraicClosure ℚ ℂ) ℂ
      (algebraMap ℚ (algebraicClosure ℚ ℂ) (1 / 2)) = 1 / 2
    rw [← IsScalarTower.algebraMap_apply]
    norm_num
  rw [hc]
  change (Gieseking.giesekingConstant : ℂ) = (1 / 2 : ℂ) * ((2 * Gieseking.giesekingConstant : ℝ) : ℂ)
  push_cast
  ring

/-- Field generated over `ℚ̄` by `log 2` and all multiple zeta values `mzv s`. -/
def mzvAndLog2Field : IntermediateField (algebraicClosure ℚ ℂ) ℂ :=
  IntermediateField.adjoin (algebraicClosure ℚ ℂ)
    ({(Real.log 2 : ℂ)} ∪ {z : ℂ | ∃ s : List ℕ, Admissible s ∧ (mzv s : ℂ) = z})

/-- **Headline Theorem 6 (`G` and `Cl₂(π/3)` are algebraically independent over `ℚ̄(log 2, MZV)`)**:
Catalan's constant and Gieseking's constant are algebraically independent even
over the infinite-transcendence-degree field generated by `log 2` and ALL multiple zeta values. -/
theorem algebraicIndependent_catalan_gieseking_over_mzv_log2 :
    AlgebraicIndependent mzvAndLog2Field
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] := by
  let genFn : Fin 2 ⊕ (ℕ ⊕ Multi) → ℂ :=
    Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)] (fun x => generators (some x))
  let L_base : IntermediateField (algebraicClosure ℚ ℂ) ℂ :=
    IntermediateField.adjoin (algebraicClosure ℚ ℂ) (Set.range genFn)
  let reidx : (Fin 2 ⊕ (ℕ ⊕ Multi)) ⊕ Fin 2 → Fin 4 ⊕ (ℕ ⊕ Multi) := fun idx =>
    match idx with
    | Sum.inl (Sum.inl 0) => Sum.inl 0
    | Sum.inl (Sum.inl 1) => Sum.inl 1
    | Sum.inl (Sum.inr x) => Sum.inr x
    | Sum.inr 0 => Sum.inl 2
    | Sum.inr 1 => Sum.inl 3
  have hreidx_inj : Function.Injective reidx := by
    rintro ((i | x) | i) ((j | y) | j) h
    · fin_cases i <;> fin_cases j <;> simp_all [reidx]
    · fin_cases i <;> simp [reidx] at h
    · fin_cases i <;> fin_cases j <;> simp [reidx] at h
    · fin_cases j <;> simp [reidx] at h
    · simpa [reidx] using h
    · fin_cases j <;> simp [reidx] at h
    · fin_cases i <;> fin_cases j <;> simp [reidx] at h
    · fin_cases i <;> simp [reidx] at h
    · fin_cases i <;> fin_cases j <;> simp_all [reidx]
  have hcomp := algebraicIndependent_pi_log2_catalan_gieseking_hoffmanGenerators.comp reidx hreidx_inj
  have heq_fn : (Sum.elim c4Vec (fun x : ℕ ⊕ Multi => generators (some x)) ∘ reidx) =
      Sum.elim genFn ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] := by
    ext idx
    rcases idx with (i | x) | i
    · fin_cases i <;> rfl
    · rfl
    · fin_cases i <;> rfl
  rw [heq_fn, IntermediateField.ai_sum_iff] at hcomp
  have hai_base : AlgebraicIndependent L_base
      ![(Catalan.catalanConstant : ℂ), (Gieseking.giesekingConstant : ℂ)] := hcomp.2
  have hsub_le : mzvAndLog2Field ≤ L_base := by
    rw [mzvAndLog2Field, IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl 1, rfl⟩
    · have hfree : (mzvAlgebra (algebraicClosure ℚ ℂ)) =
          Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range generators) :=
        MixedTate.Hoffman.FreeGenerators.assembled.2.2.1
      have hmem_mzv : (mzv s : ℂ) ∈ mzvAlgebra (algebraicClosure ℚ ℂ) :=
        Algebra.subset_adjoin ⟨s, hs, rfl⟩
      rw [hfree] at hmem_mzv
      have hadj_le : Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range generators) ≤
          L_base.toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨opt, rfl⟩
        rcases opt with _ | x
        · have hpi : (Real.pi : ℂ) ∈ L_base :=
            IntermediateField.subset_adjoin _ _ ⟨Sum.inl 0, rfl⟩
          exact L_base.pow_mem hpi 2
        · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr x, rfl⟩
      exact hadj_le hmem_mzv
  exact hai_base.mono_base hsub_le

theorem catalan_transcendental_over_mzv_log2 :
    Transcendental mzvAndLog2Field (Catalan.catalanConstant : ℂ) :=
  algebraicIndependent_catalan_gieseking_over_mzv_log2.transcendental 0

theorem gieseking_transcendental_over_mzv_log2 :
    Transcendental mzvAndLog2Field (Gieseking.giesekingConstant : ℂ) :=
  algebraicIndependent_catalan_gieseking_over_mzv_log2.transcendental 1

end OAI.NumberTheory.Transcendence.Grand
