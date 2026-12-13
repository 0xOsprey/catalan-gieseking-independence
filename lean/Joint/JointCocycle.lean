module

public import OAI.NumberTheory.Transcendence.Joint.JointKummer
public import OAI.NumberTheory.Transcendence.Catalan.HeisenbergCover
public import OAI.NumberTheory.Transcendence.Gieseking.HeisenbergCover
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Joint

open Complex IntermediateField Curves Analytic Topology Filter Series Matrix

attribute [local instance] Curves.analyticCurve

local instance instCurveTopoJoint : CurveTopo := CurveTopo.assembled
local instance instPerfectJoint : Curves.Perfect := Perfect.assembled
local instance instFreeLineJoint : FreeLine := FreeLine.assembled
local instance instProGaloisJoint : ProGalois := ProGalois.assembled

abbrev e3 : ℤ_[3] →+* ℂ :=
  Arith.Local.stdEmbInt 3

/-! ## Joint Galois automorphisms and restrictions to `GK` -/

def σ₁ : ℂ ≃ₐ[ℚ] ℂ := exists_joint_gal_1.choose
def σ₂ : ℂ ≃ₐ[ℚ] ℂ := exists_joint_gal_2.choose

theorem σ₁_Gies_K0 : ∀ x ∈ Gieseking.K0, σ₁ x = x := exists_joint_gal_1.choose_spec.1
theorem σ₁_mu : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ₁ ζ = ζ := exists_joint_gal_1.choose_spec.2.1
theorem σ₁_two : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ₁ w = w := exists_joint_gal_1.choose_spec.2.2.1
theorem σ₁_1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ₁ w = w := exists_joint_gal_1.choose_spec.2.2.2.1
theorem σ₁_alphaI : ∀ w : ℂ, w ^ 3 = Catalan.alphaI → σ₁ w = w := exists_joint_gal_1.choose_spec.2.2.2.2.1
theorem σ₁_alphaY : ∀ w : ℂ, w ^ 3 = Gieseking.alphaY → σ₁ w ≠ w := exists_joint_gal_1.choose_spec.2.2.2.2.2

theorem σ₂_Gies_K0 : ∀ x ∈ Gieseking.K0, σ₂ x = x := exists_joint_gal_2.choose_spec.1
theorem σ₂_mu : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ₂ ζ = ζ := exists_joint_gal_2.choose_spec.2.1
theorem σ₂_two : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ₂ w = w := exists_joint_gal_2.choose_spec.2.2.1
theorem σ₂_1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ₂ w = w := exists_joint_gal_2.choose_spec.2.2.2.1
theorem σ₂_alphaY : ∀ w : ℂ, w ^ 3 = Gieseking.alphaY → σ₂ w = w := exists_joint_gal_2.choose_spec.2.2.2.2.1
theorem σ₂_alphaI : ∀ w : ℂ, w ^ 3 = Catalan.alphaI → σ₂ w ≠ w := exists_joint_gal_2.choose_spec.2.2.2.2.2

theorem σ₁_Cat_K0 : ∀ x ∈ Catalan.K0, σ₁ x = x :=
  fun x hx => σ₁_Gies_K0 x (hCat_le_Gies hx)

theorem σ₂_Cat_K0 : ∀ x ∈ Catalan.K0, σ₂ x = x :=
  fun x hx => σ₂_Gies_K0 x (hCat_le_Gies hx)

def σ₁GK : GK Gieseking.K0 :=
  ⟨galRes σ₁, ((qPart Gieseking.K0).mem_fixingSubgroup_iff (galRes σ₁)).mpr fun x hx =>
    Subtype.ext (by rw [coe_galRes]; exact σ₁_Gies_K0 x.1 hx)⟩

def σ₂GK : GK Gieseking.K0 :=
  ⟨galRes σ₂, ((qPart Gieseking.K0).mem_fixingSubgroup_iff (galRes σ₂)).mpr fun x hx =>
    Subtype.ext (by rw [coe_galRes]; exact σ₂_Gies_K0 x.1 hx)⟩

def σ₁Cat : GK Catalan.K0 :=
  ⟨galRes σ₁, ((qPart Catalan.K0).mem_fixingSubgroup_iff (galRes σ₁)).mpr fun x hx =>
    Subtype.ext (by rw [coe_galRes]; exact σ₁_Cat_K0 x.1 hx)⟩

def σ₂Cat : GK Catalan.K0 :=
  ⟨galRes σ₂, ((qPart Catalan.K0).mem_fixingSubgroup_iff (galRes σ₂)).mpr fun x hx =>
    Subtype.ext (by rw [coe_galRes]; exact σ₂_Cat_K0 x.1 hx)⟩

/-! ## General root-fixing helpers -/

lemma sigma_negOne_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = -1) : σ r = r := by
  have h1 : (-r) ^ (3 ^ n) = 1 := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := hμ n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

lemma sigma_I_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = I) : σ r = r := by
  let iroot : ℂ := (-1 : ℂ) ^ n * I
  have hiroot_pow : iroot ^ (3 ^ n) = I := by
    clear hr
    induction n with
    | zero => simp [iroot]
    | succ k ih =>
      rw [pow_succ', pow_mul]
      have hstep : ((-1 : ℂ) ^ (k + 1) * I) ^ 3 = (-1 : ℂ) ^ k * I := by
        have hi3 : I ^ 3 = -I := by rw [pow_succ', I_sq]; ring
        have hm1_3 : ((-1 : ℂ) ^ (k + 1)) ^ 3 = (-1 : ℂ) ^ (k + 1) := by
          rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · rw [hm]; simp
          · rw [hm]; simp [pow_add]; norm_num
        calc ((-1 : ℂ) ^ (k + 1) * I) ^ 3
            = ((-1 : ℂ) ^ (k + 1)) ^ 3 * I ^ 3 := by ring
          _ = (-1 : ℂ) ^ (k + 1) * (-I) := by rw [hm1_3, hi3]
          _ = (-1 : ℂ) ^ k * I := by rw [pow_succ']; ring
      dsimp [iroot] at ih ⊢
      rw [hstep, ih]
  have hiroot_ne : iroot ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero n (by decide))] at hiroot_pow
    exact Complex.I_ne_zero hiroot_pow.symm
  have hq : (r / iroot) ^ (3 ^ n) = 1 := by
    rw [div_pow, hr, hiroot_pow, div_self Complex.I_ne_zero]
  have hσq := hμ n (r / iroot) hq
  have hσi : σ iroot = iroot :=
    hK0 iroot (Catalan.K0.mul_mem (Catalan.K0.pow_mem (Catalan.K0.neg_mem Catalan.K0.one_mem) n)
      Catalan.I_mem_K0)
  rw [map_div₀, hσi, div_eq_div_iff hiroot_ne hiroot_ne] at hσq
  exact mul_right_cancel₀ hiroot_ne hσq

lemma sigma_negTwo_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = -2) : σ r = r := by
  have h1 : (-r) ^ (3 ^ n) = 2 := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := h2 n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

lemma sigma_Im1_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (h1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ w = w)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = I - 1) : σ r = r := by
  have h1 : (-r) ^ (3 ^ n) = 1 - I := by
    rw [neg_pow, Odd.neg_one_pow (Odd.pow (by decide : Odd 3)), hr]; ring
  have hσ := h1mI n (-r) h1
  rw [map_neg] at hσ
  exact neg_inj.mp hσ

lemma sigma_ptZeta6_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = Gieseking.ptZeta6Val) : σ r = r := by
  have h1 : r ^ (3 ^ (n + 1)) = -1 := by
    rw [pow_succ, pow_mul, hr, Gieseking.ptZeta6Val_pow_three]
  exact sigma_negOne_pow_root σ hμ (n + 1) h1

lemma sigma_one_sub_ptZeta6_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = 1 - Gieseking.ptZeta6Val) : σ r = r := by
  have h1 : r ^ (3 ^ (n + 1)) = -1 := by
    rw [pow_succ, pow_mul, hr, Gieseking.one_sub_ptZeta6Val_pow_three]
  exact sigma_negOne_pow_root σ hμ (n + 1) h1

lemma sigma_ptZeta6_sub_one_pow_root (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (n : ℕ) {r : ℂ} (hr : r ^ (3 ^ n) = Gieseking.ptZeta6Val - 1) : σ r = r := by
  have h1 : r ^ (3 ^ (n + 1)) = 1 := by
    rw [pow_succ, pow_mul, hr]
    calc (Gieseking.ptZeta6Val - 1) ^ 3 = -(1 - Gieseking.ptZeta6Val) ^ 3 := by ring
      _ = -(-1) := by rw [Gieseking.one_sub_ptZeta6Val_pow_three]
      _ = 1 := by ring
  exact hμ (n + 1) r h1

/-! ## Catalan cocycle `δ_Cat`, `c_Cat`, and weight-1 vanishing -/

def δ_Cat (g : GK Catalan.K0) : ProPath Catalan.yc Catalan.yc :=
  (ProPath.of Catalan.gammaPath).symm.trans (ProPath.galK Catalan.xPt Catalan.yPt g (ProPath.of Catalan.gammaPath))

def c_Cat (g : GK Catalan.K0) : ℤ_[3] :=
  (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [false, true]

lemma sigma_Cat_xc (σ : ℂ ≃ₐ[ℚ] ℂ) (hK0 : ∀ x ∈ Catalan.K0, σ x = x) (r : Catalan.line.R) :
    σ (Catalan.xc r) = Catalan.xc r :=
  hK0 (Catalan.xc r) (by change Catalan.ιK0 (Catalan.xPt r) ∈ Catalan.K0; exact (Catalan.xPt r).2)

lemma sigma_Cat_yc (σ : ℂ ≃ₐ[ℚ] ℂ) (hK0 : ∀ x ∈ Catalan.K0, σ x = x) (r : Catalan.line.R) :
    σ (Catalan.yc r) = Catalan.yc r :=
  hK0 (Catalan.yc r) (by change Catalan.ιK0 (Catalan.yPt r) ∈ Catalan.K0; exact (Catalan.yPt r).2)

lemma kummerEt_Cat_conj_xc_id (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w)
    (i : Bool) (n : ℕ) (u : (Catalan.kummerEt i n).Fiber Catalan.xc) :
    Sol.conj σ (sigma_Cat_xc σ hK0) u = u := by
  apply ((Catalan.kummerRoot i n).equiv _).injective
  ext1
  change σ (Catalan.kummerEval u) = Catalan.kummerEval u
  have hpow := Catalan.kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, Catalan.xc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero] at hpow
    exact sigma_negOne_pow_root σ hμ n hpow
  · rw [poleUnit_val, map_sub, Catalan.xc_t, Sol.commutes, Catalan.poles_true, map_one] at hpow
    have hpow' : (Catalan.kummerEval u) ^ (3 ^ n) = -2 := by rw [hpow]; norm_num
    exact sigma_negTwo_pow_root σ h2 n hpow'

lemma kummerEt_Cat_conj_yc_id (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ w = w)
    (i : Bool) (n : ℕ) (u : (Catalan.kummerEt i n).Fiber Catalan.yc) :
    Sol.conj σ (sigma_Cat_yc σ hK0) u = u := by
  apply ((Catalan.kummerRoot i n).equiv _).injective
  ext1
  change σ (Catalan.kummerEval u) = Catalan.kummerEval u
  have hpow := Catalan.kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, Catalan.yc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero] at hpow
    exact sigma_I_pow_root σ hK0 hμ n hpow
  · rw [poleUnit_val, map_sub, Catalan.yc_t, Sol.commutes, Catalan.poles_true, map_one] at hpow
    exact sigma_Im1_pow_root σ h1mI n hpow

theorem δ_Cat_weight1_zero (σ : ℂ ≃ₐ[ℚ] ℂ) (g : GK Catalan.K0)
    (hσ_eq : galRes σ = (g : GQ))
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w)
    (h1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ w = w)
    (i : Bool) : (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [i] = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [Catalan.proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := Catalan.kummerEt_fiber_nonempty i n Catalan.yc
  let B := Catalan.kummerEt i n
  let p₀ : B.Fiber Catalan.xc := (B.tr (.of Catalan.gammaPath)).symm q₀
  have hrel : ProPath.GalRel σ (.of Catalan.gammaPath)
      (ProPath.galK Catalan.xPt Catalan.yPt g (.of Catalan.gammaPath)) :=
    ProPath.galK_rel Catalan.xPt Catalan.yPt g (.of Catalan.gammaPath) hσ_eq
  have hconj := hrel.tr_conj B p₀
  rw [kummerEt_Cat_conj_xc_id σ hK0 hμ h2 i n p₀,
    kummerEt_Cat_conj_yc_id σ hK0 hμ h1mI i n _] at hconj
  have htrδ : B.tr (δ_Cat g) q₀ = q₀ := by
    dsimp [δ_Cat]
    rw [B.tr_trans, B.tr_symm]
    change B.tr (ProPath.galK Catalan.xPt Catalan.yPt g (ProPath.of Catalan.gammaPath)) p₀ = q₀
    rw [hconj]
    simp [p₀]
  have hloop := Catalan.kummerEt_loop_chars i n q₀ (δ_Cat g)
  rw [htrδ, div_self (Catalan.kummerEval_ne_zero q₀)] at hloop
  have hexp1 : Complex.exp (2 * Real.pi * I *
      (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℕ) : ℂ) /
        ((3 ^ n : ℕ) : ℂ)) = 1 :=
    hloop.symm
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℕ) : ℂ) =
      (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have hm' : (2 * Real.pi * I) *
        (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℕ) : ℂ) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      have : 2 * Real.pi * I *
          (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℕ) : ℂ) /
          ((3 ^ n : ℕ) : ℂ) = m * (2 * Real.pi * I) := hm
      field_simp [h3ne] at this ⊢
      linear_combination this
    exact mul_left_cancel₀ h2pi_ne hm'
  have hm_int : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℤ) =
      m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hnonneg : (0 : ℤ) ≤ (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val :=
    Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval0 : (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val = 0 := by
    have h0 : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Cat g) [i]).val : ℤ) = 0 := by
      rw [hm_int, hm0]; simp
    exact_mod_cast h0
  exact ZMod.val_injective (3 ^ n) (by simpa using hval0)

theorem galK_Cat_loop_weight1 (σ : ℂ ≃ₐ[ℚ] ℂ) (g : GK Catalan.K0)
    (hσ_eq : galRes σ = (g : GQ))
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ w = w)
    (ℓ : ProPath Catalan.yc Catalan.yc) (i : Bool) :
    (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt g ℓ)) [i] =
      (Catalan.bBasis.proBetti ℤ_[3] 2 ℓ) [i] := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [Catalan.proBetti_zmod_pow_coeff, Catalan.proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := Catalan.kummerEt_fiber_nonempty i n Catalan.yc
  let B := Catalan.kummerEt i n
  have hrel : ProPath.GalRel σ ℓ (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) :=
    ProPath.galK_rel Catalan.yPt Catalan.yPt g ℓ hσ_eq
  have hconj := hrel.tr_conj B q₀
  rw [kummerEt_Cat_conj_yc_id σ hK0 hμ h1mI i n q₀,
    kummerEt_Cat_conj_yc_id σ hK0 hμ h1mI i n _] at hconj
  have hloop1 := Catalan.kummerEt_loop_chars i n q₀ (ProPath.galK Catalan.yPt Catalan.yPt g ℓ)
  have hloop2 := Catalan.kummerEt_loop_chars i n q₀ ℓ
  rw [hconj] at hloop1
  have hexp : Complex.exp (2 * Real.pi * I *
      (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
          (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℕ) : ℂ) /
      ((3 ^ n : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * I *
      (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ)) :=
    hloop1.symm.trans hloop2
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℕ) : ℂ) -
      (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) =
      (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have : 2 * Real.pi * I *
        ((((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
            (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℕ) : ℂ) -
         (((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ)) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      field_simp [h3ne] at hm ⊢
      linear_combination hm
    exact mul_left_cancel₀ h2pi_ne this
  have hm_int : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℤ) -
      ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) = m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt1 : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hlt2 : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hn1 : (0 : ℤ) ≤ (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val := Int.natCast_nonneg _
  have hn2 : (0 : ℤ) ≤ (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval : (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val =
      (Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := by
    have h0 : ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Catalan.yPt Catalan.yPt g ℓ) [i]).val : ℤ) =
        ((Catalan.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) := by
      rw [← sub_eq_zero, hm_int, hm0]; simp
    exact_mod_cast h0
  exact (ZMod.val_injective (3 ^ n)) hval

/-! ## Gieseking cocycle `δ_Gies`, `c_Gies`, and weight-1 vanishing -/

def δ_Gies (g : GK Gieseking.K0) : ProPath Gieseking.yc Gieseking.yc :=
  (ProPath.of Gieseking.gammaPath).symm.trans (ProPath.galK Gieseking.xPt Gieseking.yPt g (ProPath.of Gieseking.gammaPath))

def c_Gies (g : GK Gieseking.K0) : ℤ_[3] :=
  (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [false, true]

lemma sigma_Gies_xc (σ : ℂ ≃ₐ[ℚ] ℂ) (hK0 : ∀ x ∈ Gieseking.K0, σ x = x) (r : Gieseking.line.R) :
    σ (Gieseking.xc r) = Gieseking.xc r :=
  hK0 (Gieseking.xc r) (by change Gieseking.ιK0 (Gieseking.xPt r) ∈ Gieseking.K0; exact (Gieseking.xPt r).2)

lemma sigma_Gies_yc (σ : ℂ ≃ₐ[ℚ] ℂ) (hK0 : ∀ x ∈ Gieseking.K0, σ x = x) (r : Gieseking.line.R) :
    σ (Gieseking.yc r) = Gieseking.yc r :=
  hK0 (Gieseking.yc r) (by change Gieseking.ιK0 (Gieseking.yPt r) ∈ Gieseking.K0; exact (Gieseking.yPt r).2)

lemma kummerEt_Gies_conj_xc_id (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w)
    (i : Bool) (n : ℕ) (u : (Gieseking.kummerEt i n).Fiber Gieseking.xc) :
    Sol.conj σ (sigma_Gies_xc σ hK0) u = u := by
  apply ((Gieseking.kummerRoot i n).equiv _).injective
  ext1
  change σ (Gieseking.kummerEval u) = Gieseking.kummerEval u
  have hpow := Gieseking.kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, Gieseking.xc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero] at hpow
    exact sigma_negOne_pow_root σ hμ n hpow
  · rw [poleUnit_val, map_sub, Gieseking.xc_t, Sol.commutes, Gieseking.poles_true, map_one] at hpow
    have hpow' : (Gieseking.kummerEval u) ^ (3 ^ n) = -2 := by rw [hpow]; norm_num
    exact sigma_negTwo_pow_root σ h2 n hpow'

lemma kummerEt_Gies_conj_yc_id (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (i : Bool) (n : ℕ) (u : (Gieseking.kummerEt i n).Fiber Gieseking.yc) :
    Sol.conj σ (sigma_Gies_yc σ hK0) u = u := by
  apply ((Gieseking.kummerRoot i n).equiv _).injective
  ext1
  change σ (Gieseking.kummerEval u) = Gieseking.kummerEval u
  have hpow := Gieseking.kummerEval_pow u
  cases i
  · rw [poleUnit_val, map_sub, Gieseking.yc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero] at hpow
    exact sigma_ptZeta6_pow_root σ hμ n hpow
  · rw [poleUnit_val, map_sub, Gieseking.yc_t, Sol.commutes, Gieseking.poles_true, map_one] at hpow
    exact sigma_ptZeta6_sub_one_pow_root σ hμ n hpow

theorem δ_Gies_weight1_zero (σ : ℂ ≃ₐ[ℚ] ℂ) (g : GK Gieseking.K0)
    (hσ_eq : galRes σ = (g : GQ))
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w)
    (i : Bool) : (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [i] = 0 := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [Gieseking.proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := Gieseking.kummerEt_fiber_nonempty i n Gieseking.yc
  let B := Gieseking.kummerEt i n
  let p₀ : B.Fiber Gieseking.xc := (B.tr (.of Gieseking.gammaPath)).symm q₀
  have hrel : ProPath.GalRel σ (.of Gieseking.gammaPath)
      (ProPath.galK Gieseking.xPt Gieseking.yPt g (.of Gieseking.gammaPath)) :=
    ProPath.galK_rel Gieseking.xPt Gieseking.yPt g (.of Gieseking.gammaPath) hσ_eq
  have hconj := hrel.tr_conj B p₀
  rw [kummerEt_Gies_conj_xc_id σ hK0 hμ h2 i n p₀,
    kummerEt_Gies_conj_yc_id σ hK0 hμ i n _] at hconj
  have htrδ : B.tr (δ_Gies g) q₀ = q₀ := by
    dsimp [δ_Gies]
    rw [B.tr_trans, B.tr_symm]
    change B.tr (ProPath.galK Gieseking.xPt Gieseking.yPt g (ProPath.of Gieseking.gammaPath)) p₀ = q₀
    rw [hconj]
    simp [p₀]
  have hloop := Gieseking.kummerEt_loop_chars i n q₀ (δ_Gies g)
  rw [htrδ, div_self (Gieseking.kummerEval_ne_zero q₀)] at hloop
  have hexp1 : Complex.exp (2 * Real.pi * I *
      (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℕ) : ℂ) /
        ((3 ^ n : ℕ) : ℂ)) = 1 :=
    hloop.symm
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℕ) : ℂ) =
      (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have hm' : (2 * Real.pi * I) *
        (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℕ) : ℂ) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      have : 2 * Real.pi * I *
          (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℕ) : ℂ) /
          ((3 ^ n : ℕ) : ℂ) = m * (2 * Real.pi * I) := hm
      field_simp [h3ne] at this ⊢
      linear_combination this
    exact mul_left_cancel₀ h2pi_ne hm'
  have hm_int : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℤ) =
      m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hnonneg : (0 : ℤ) ≤ (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val :=
    Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval0 : (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val = 0 := by
    have h0 : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 (δ_Gies g) [i]).val : ℤ) = 0 := by
      rw [hm_int, hm0]; simp
    exact_mod_cast h0
  exact ZMod.val_injective (3 ^ n) (by simpa using hval0)

theorem galK_Gies_loop_weight1 (σ : ℂ ≃ₐ[ℚ] ℂ) (g : GK Gieseking.K0)
    (hσ_eq : galRes σ = (g : GQ))
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (ℓ : ProPath Gieseking.yc Gieseking.yc) (i : Bool) :
    (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ)) [i] =
      (Gieseking.bBasis.proBetti ℤ_[3] 2 ℓ) [i] := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [Gieseking.proBetti_zmod_pow_coeff, Gieseking.proBetti_zmod_pow_coeff]
  obtain ⟨q₀⟩ := Gieseking.kummerEt_fiber_nonempty i n Gieseking.yc
  let B := Gieseking.kummerEt i n
  have hrel : ProPath.GalRel σ ℓ (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) :=
    ProPath.galK_rel Gieseking.yPt Gieseking.yPt g ℓ hσ_eq
  have hconj := hrel.tr_conj B q₀
  rw [kummerEt_Gies_conj_yc_id σ hK0 hμ i n q₀,
    kummerEt_Gies_conj_yc_id σ hK0 hμ i n _] at hconj
  have hloop1 := Gieseking.kummerEt_loop_chars i n q₀ (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ)
  have hloop2 := Gieseking.kummerEt_loop_chars i n q₀ ℓ
  rw [hconj] at hloop1
  have hexp : Complex.exp (2 * Real.pi * I *
      (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
          (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℕ) : ℂ) /
      ((3 ^ n : ℕ) : ℂ)) =
      Complex.exp (2 * Real.pi * I *
      (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) / ((3 ^ n : ℕ) : ℂ)) :=
    hloop1.symm.trans hloop2
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero n (by decide))
  have h2pi_ne : (2 : ℂ) * Real.pi * I ≠ 0 := by simp [Real.pi_ne_zero]
  have hm_eq : (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℕ) : ℂ) -
      (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ) =
      (m : ℂ) * ((3 ^ n : ℕ) : ℂ) := by
    have : 2 * Real.pi * I *
        ((((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
            (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℕ) : ℂ) -
         (((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℕ) : ℂ)) =
        (2 * Real.pi * I) * ((m : ℂ) * ((3 ^ n : ℕ) : ℂ)) := by
      field_simp [h3ne] at hm ⊢
      linear_combination hm
    exact mul_left_cancel₀ h2pi_ne this
  have hm_int : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℤ) -
      ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) = m * (3 ^ n : ℕ) := by
    exact_mod_cast hm_eq
  have hpow_pos : (0 : ℤ) < (3 ^ n : ℕ) := by positivity
  have hlt1 : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hlt2 : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) < (3 ^ n : ℕ) :=
    Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hn1 : (0 : ℤ) ≤ (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val := Int.natCast_nonneg _
  have hn2 : (0 : ℤ) ≤ (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := Int.natCast_nonneg _
  have hm0 : m = 0 := by
    have hm_le : m ≤ 0 := by nlinarith
    have hm_ge : 0 ≤ m := by nlinarith
    omega
  have hval : (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
      (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val =
      (Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val := by
    have h0 : ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1
        (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ) [i]).val : ℤ) =
        ((Gieseking.bBasis.proBetti (ZMod (3 ^ n)) 1 ℓ [i]).val : ℤ) := by
      rw [← sub_eq_zero, hm_int, hm0]; simp
    exact_mod_cast h0
  exact (ZMod.val_injective (3 ^ n)) hval

/-! ## Weight-2 commutator decomposition and power-product cocycle formulas -/

def CatWeight1Fix (g : GK Catalan.K0) : Prop :=
  (∀ i : Bool, (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [i] = 0) ∧
  (∀ (ℓ : ProPath Catalan.yc Catalan.yc) (i : Bool),
    (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt g ℓ)) [i] =
      (Catalan.bBasis.proBetti ℤ_[3] 2 ℓ) [i])

def GiesWeight1Fix (g : GK Gieseking.K0) : Prop :=
  (∀ i : Bool, (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [i] = 0) ∧
  (∀ (ℓ : ProPath Gieseking.yc Gieseking.yc) (i : Bool),
    (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt g ℓ)) [i] =
      (Gieseking.bBasis.proBetti ℤ_[3] 2 ℓ) [i])

lemma catWeight1Fix_σ₁ : CatWeight1Fix σ₁Cat :=
  ⟨δ_Cat_weight1_zero σ₁ σ₁Cat rfl σ₁_Cat_K0 σ₁_mu σ₁_two σ₁_1mI,
   galK_Cat_loop_weight1 σ₁ σ₁Cat rfl σ₁_Cat_K0 σ₁_mu σ₁_1mI⟩

lemma catWeight1Fix_σ₂ : CatWeight1Fix σ₂Cat :=
  ⟨δ_Cat_weight1_zero σ₂ σ₂Cat rfl σ₂_Cat_K0 σ₂_mu σ₂_two σ₂_1mI,
   galK_Cat_loop_weight1 σ₂ σ₂Cat rfl σ₂_Cat_K0 σ₂_mu σ₂_1mI⟩

lemma giesWeight1Fix_σ₁ : GiesWeight1Fix σ₁GK :=
  ⟨δ_Gies_weight1_zero σ₁ σ₁GK rfl σ₁_Gies_K0 σ₁_mu σ₁_two,
   galK_Gies_loop_weight1 σ₁ σ₁GK rfl σ₁_Gies_K0 σ₁_mu⟩

lemma giesWeight1Fix_σ₂ : GiesWeight1Fix σ₂GK :=
  ⟨δ_Gies_weight1_zero σ₂ σ₂GK rfl σ₂_Gies_K0 σ₂_mu σ₂_two,
   galK_Gies_loop_weight1 σ₂ σ₂GK rfl σ₂_Gies_K0 σ₂_mu⟩

private lemma gk_fix {K : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ K]
    (g : GK K) {σ : ℂ ≃ₐ[ℚ] ℂ} (hσ : galRes σ = (g : GQ)) {x : ℂ} (hx : x ∈ K) : σ x = x := by
  have hy : IsAlgebraic ℚ (⟨x, hx⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  have hxℂ : IsAlgebraic ℚ x := by
    rcases hy with ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    have h := congrArg (algebraMap K ℂ) hp
    have hxval : algebraMap K ℂ (⟨x, hx⟩ : K) = x := rfl
    rw [map_zero] at h
    rw [Polynomial.aeval_def]
    rw [show algebraMap ℚ ℂ = (algebraMap K ℂ).comp (algebraMap ℚ K) from
      RingHom.ext fun q => by simp]
    rw [← hxval, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def]
    exact h
  have hxqbar : x ∈ algebraicClosure ℚ ℂ := by
    rw [← IntermediateField.acl_bot, IntermediateField.mem_acl]
    exact hxℂ.tower_top _
  have h := ((qPart K).mem_fixingSubgroup_iff (galRes σ)).mp (hσ.symm ▸ g.2) ⟨x, hxqbar⟩ hx
  rw [Subtype.ext_iff, coe_galRes] at h
  exact h

private lemma series_map_toZMod_smul_zero (c : ℤ_[3]) (hc : PadicInt.toZMod c = 0)
    (S : TWords ℤ_[3] Bool 2) :
    Series.map PadicInt.toZMod (c • S) = 0 := by
  ext l hl
  simp only [Series.map_apply]
  have hget : Series.get (c • S) l = c * Series.get S l := by simp
  rw [hget, map_mul, hc, zero_mul]
  simp

private lemma series_map_toZMod_one_add_smul_eq (c : ℤ_[3]) (S : TWords ℤ_[3] Bool 2)
    (S' : TWords (ZMod 3) Bool 2) (hS : Series.map PadicInt.toZMod S = S') :
    Series.map PadicInt.toZMod (1 + c • S) = 1 + PadicInt.toZMod c • S' := by
  subst hS
  ext l hl
  simp only [Series.map_apply]
  have h1 : Series.get (1 + c • S) l = Series.get (1 : TWords ℤ_[3] Bool 2) l + c * Series.get S l := by
    simp
  have h2 : Series.get (1 + PadicInt.toZMod c • Series.map PadicInt.toZMod S) l =
      Series.get (1 : TWords (ZMod 3) Bool 2) l + PadicInt.toZMod c * PadicInt.toZMod (Series.get S l) := by
    simp [Series.map_apply]
  rw [h1, map_add, map_mul, h2]
  rcases l with _ | _ <;> simp [Series.one_apply]

lemma proBetti_Cat_galK_one
    (x' : Sol (RingHom.id Catalan.K0) Catalan.line.R)
    (y' : Sol (RingHom.id Catalan.K0) Catalan.line.R)
    (p : ProPath (x'.extend Catalan.ιK0) (y'.extend Catalan.ιK0)) :
    Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK x' y' (1 : GK Catalan.K0) p) =
      Catalan.bBasis.proBetti ℤ_[3] 2 p := by
  apply Series.coeff_injective
  have hgal := Catalan.bBasis.map_gal_proBetti 2 x' y' (ZHat.continuous_proj Catalan.p3) 1 p
  rw [map_one, map_one, Units.val_one, Matrix.one_mulVec] at hgal
  exact hgal.symm

lemma proBetti_Gies_galK_one
    (x' : Sol (RingHom.id Gieseking.K0) Gieseking.line.R)
    (y' : Sol (RingHom.id Gieseking.K0) Gieseking.line.R)
    (p : ProPath (x'.extend Gieseking.ιK0) (y'.extend Gieseking.ιK0)) :
    Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK x' y' (1 : GK Gieseking.K0) p) =
      Gieseking.bBasis.proBetti ℤ_[3] 2 p := by
  apply Series.coeff_injective
  have hgal := Gieseking.bBasis.map_gal_proBetti 2 x' y' (ZHat.continuous_proj Gieseking.p3) 1 p
  rw [map_one, map_one, Units.val_one, Matrix.one_mulVec] at hgal
  exact hgal.symm

lemma catWeight1Fix_one : CatWeight1Fix 1 := by
  refine ⟨fun i => ?_, fun ℓ i => ?_⟩
  · dsimp [δ_Cat]
    rw [Catalan.bBasis.proBetti_trans, Catalan.bBasis.proBetti_symm, proBetti_Cat_galK_one]
    have hunit : IsUnit (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)) :=
      isUnit_of_aug_one (Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _)
    rw [Ring.mul_inverse_cancel _ hunit]
    simp [Series.one_apply]
  · rw [proBetti_Cat_galK_one]

lemma giesWeight1Fix_one : GiesWeight1Fix 1 := by
  refine ⟨fun i => ?_, fun ℓ i => ?_⟩
  · dsimp [δ_Gies]
    rw [Gieseking.bBasis.proBetti_trans, Gieseking.bBasis.proBetti_symm, proBetti_Gies_galK_one]
    have hunit : IsUnit (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)) :=
      isUnit_of_aug_one (Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _)
    rw [Ring.mul_inverse_cancel _ hunit]
    simp [Series.one_apply]
  · rw [proBetti_Gies_galK_one]

lemma catWeight1Fix_mul {g h : GK Catalan.K0}
    (hg : CatWeight1Fix g) (hh : CatWeight1Fix h) : CatWeight1Fix (g * h) := by
  refine ⟨fun i => ?_, fun ℓ i => ?_⟩
  · have hgal_mul : ProPath.galK Catalan.xPt Catalan.yPt (g * h) (ProPath.of Catalan.gammaPath) =
        (ProPath.of Catalan.gammaPath).trans
          ((δ_Cat g).trans (ProPath.galK Catalan.yPt Catalan.yPt g (δ_Cat h))) := by
      rw [ProPath.galK_mul]
      have hstep : ∀ k : GK Catalan.K0,
          ProPath.galK Catalan.xPt Catalan.yPt k (ProPath.of Catalan.gammaPath) =
            (ProPath.of Catalan.gammaPath).trans (δ_Cat k) := fun k => by
        dsimp [δ_Cat]
        rw [← ProPath.trans_assoc (ProPath.of Catalan.gammaPath), ProPath.trans_symm, ProPath.refl_trans]
      rw [hstep h, ProPath.galK_trans, hstep g, ProPath.trans_assoc]
    have hp : Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat (g * h)) =
        Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt g (δ_Cat h)) *
          Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g) := by
      dsimp [δ_Cat]
      rw [hgal_mul, Catalan.bBasis.proBetti_trans, Catalan.bBasis.proBetti_trans,
        Catalan.bBasis.proBetti_symm, mul_assoc]
      have hunit : IsUnit (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)) :=
        isUnit_of_aug_one (Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _)
      rw [Ring.mul_inverse_cancel _ hunit, mul_one, Catalan.bBasis.proBetti_trans]
      rfl
    rw [hp, Catalan.twords2_mul_word1]
    have h0a : (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [] = 1 :=
      Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
    have h0b : (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt g (δ_Cat h))) [] = 1 :=
      Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
    rw [h0a, h0b, hg.1 i, hg.2 (δ_Cat h) i, hh.1 i]
    ring
  · rw [ProPath.galK_mul, hg.2 _ i, hh.2 _ i]

lemma giesWeight1Fix_mul {g h : GK Gieseking.K0}
    (hg : GiesWeight1Fix g) (hh : GiesWeight1Fix h) : GiesWeight1Fix (g * h) := by
  refine ⟨fun i => ?_, fun ℓ i => ?_⟩
  · have hgal_mul : ProPath.galK Gieseking.xPt Gieseking.yPt (g * h) (ProPath.of Gieseking.gammaPath) =
        (ProPath.of Gieseking.gammaPath).trans
          ((δ_Gies g).trans (ProPath.galK Gieseking.yPt Gieseking.yPt g (δ_Gies h))) := by
      rw [ProPath.galK_mul]
      have hstep : ∀ k : GK Gieseking.K0,
          ProPath.galK Gieseking.xPt Gieseking.yPt k (ProPath.of Gieseking.gammaPath) =
            (ProPath.of Gieseking.gammaPath).trans (δ_Gies k) := fun k => by
        dsimp [δ_Gies]
        rw [← ProPath.trans_assoc (ProPath.of Gieseking.gammaPath), ProPath.trans_symm, ProPath.refl_trans]
      rw [hstep h, ProPath.galK_trans, hstep g, ProPath.trans_assoc]
    have hp : Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies (g * h)) =
        Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt g (δ_Gies h)) *
          Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g) := by
      dsimp [δ_Gies]
      rw [hgal_mul, Gieseking.bBasis.proBetti_trans, Gieseking.bBasis.proBetti_trans,
        Gieseking.bBasis.proBetti_symm, mul_assoc]
      have hunit : IsUnit (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)) :=
        isUnit_of_aug_one (Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _)
      rw [Ring.mul_inverse_cancel _ hunit, mul_one, Gieseking.bBasis.proBetti_trans]
      rfl
    rw [hp, Gieseking.twords2_mul_word1]
    have h0a : (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [] = 1 :=
      Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
    have h0b : (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt g (δ_Gies h))) [] = 1 :=
      Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
    rw [h0a, h0b, hg.1 i, hg.2 (δ_Gies h) i, hh.1 i]
    ring
  · rw [ProPath.galK_mul, hg.2 _ i, hh.2 _ i]

lemma catWeight1Fix_pow {g : GK Catalan.K0} (hg : CatWeight1Fix g) (k : ℕ) :
    CatWeight1Fix (g ^ k) := by
  induction k with
  | zero => simpa using catWeight1Fix_one
  | succ k ih => rw [pow_succ]; exact catWeight1Fix_mul ih hg

lemma giesWeight1Fix_pow {g : GK Gieseking.K0} (hg : GiesWeight1Fix g) (k : ℕ) :
    GiesWeight1Fix (g ^ k) := by
  induction k with
  | zero => simpa using giesWeight1Fix_one
  | succ k ih => rw [pow_succ]; exact giesWeight1Fix_mul ih hg

theorem proBetti_δ_Cat {g : GK Catalan.K0} (hg : CatWeight1Fix g) :
    Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g) = 1 + c_Cat g • Catalan.C_comm := by
  have hgp := Catalan.isGroupLike2_proBetti (δ_Cat g)
  have hf0 := hg.1 false
  have ht0 := hg.1 true
  have hii (i : Bool) : (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [i, i] = 0 := by
    have h := hgp.2.1 i
    have hi : (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [i] = 0 := by cases i <;> assumption
    rw [hi] at h
    have h2 : (2 : ℤ_[3]) * (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [i, i] = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have htf : (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat g)) [true, false] = -c_Cat g := by
    have h := hgp.2.2
    rw [hf0, ht0] at h
    dsimp [c_Cat]
    linear_combination h
  ext l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp [hgp.1, Catalan.C_comm]
  · cases a <;> simp [hf0, ht0, Catalan.C_comm]
  · cases a <;> cases b <;> simp [hii false, hii true, htf, Catalan.C_comm, c_Cat]
  · simp at hl

theorem proBetti_δ_Gies {g : GK Gieseking.K0} (hg : GiesWeight1Fix g) :
    Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g) = 1 + c_Gies g • Gieseking.C_comm := by
  have hgp := Gieseking.isGroupLike2_proBetti (δ_Gies g)
  have hf0 := hg.1 false
  have ht0 := hg.1 true
  have hii (i : Bool) : (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [i, i] = 0 := by
    have h := hgp.2.1 i
    have hi : (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [i] = 0 := by cases i <;> assumption
    rw [hi] at h
    have h2 : (2 : ℤ_[3]) * (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [i, i] = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have htf : (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies g)) [true, false] = -c_Gies g := by
    have h := hgp.2.2
    rw [hf0, ht0] at h
    dsimp [c_Gies]
    linear_combination h
  ext l hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
  · simp [hgp.1, Gieseking.C_comm]
  · cases a <;> simp [hf0, ht0, Gieseking.C_comm]
  · cases a <;> cases b <;> simp [hii false, hii true, htf, Gieseking.C_comm, c_Gies]
  · simp at hl

lemma proBetti_galK_Cat_comm_fix {h : GK Catalan.K0} (hh : CatWeight1Fix h) :
    Catalan.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of Catalan.comm_yc)) =
      1 - Catalan.C_comm := by
  have htrans : ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of Catalan.comm_yc) =
      (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc false))).trans
        ((ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc true))).trans
          ((ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc false).symm)).trans
            (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc true).symm)))) := by
    dsimp [Catalan.comm_yc]
    simp only [ProPath.of_trans, ProPath.galK_trans]
  have hsymm (i : Bool) :
      ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc i).symm) =
        (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc i))).symm := by
    obtain ⟨σ, hσ⟩ := galRes_surjective (h : GQ)
    have hrel := (ProPath.galK_rel Catalan.yPt Catalan.yPt h
      (ProPath.of (Catalan.bBasis.gen Catalan.yc i)) hσ).symm
    rw [← ProPath.of_symm] at hrel
    exact (ProPath.galK_rel Catalan.yPt Catalan.yPt h
      (ProPath.of (Catalan.bBasis.gen Catalan.yc i).symm) hσ).unique hrel
  rw [htrans, hsymm false, hsymm true]
  simp only [PathBasis.proBetti_trans, PathBasis.proBetti_symm]
  have hf0 : (Catalan.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc false)))) [] = 1 :=
    Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have ht0 : (Catalan.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc true)))) [] = 1 :=
    Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have hw (i j : Bool) :
      (Catalan.bBasis.proBetti ℤ_[3] 2
          (ProPath.galK Catalan.yPt Catalan.yPt h (ProPath.of (Catalan.bBasis.gen Catalan.yc i)))) [j] =
        if i = j then 1 else 0 := by
    rw [hh.2, PathBasis.proBetti_of, PathBasis.betti_gen]
    simp [Series.X_apply, eq_comm]
  have hres := Catalan.comm_series_eq hf0 (by simpa using hw false false) (by simpa using hw false true)
    ht0 (by simpa using hw true false) (by simpa using hw true true)
  simpa [Catalan.C_comm, mul_assoc] using hres

lemma proBetti_galK_Gies_comm_fix {h : GK Gieseking.K0} (hh : GiesWeight1Fix h) :
    Gieseking.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of Gieseking.comm_yc)) =
      1 - Gieseking.C_comm := by
  have htrans : ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of Gieseking.comm_yc) =
      (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc false))).trans
        ((ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc true))).trans
          ((ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc false).symm)).trans
            (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc true).symm)))) := by
    dsimp [Gieseking.comm_yc]
    simp only [ProPath.of_trans, ProPath.galK_trans]
  have hsymm (i : Bool) :
      ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc i).symm) =
        (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc i))).symm := by
    obtain ⟨σ, hσ⟩ := galRes_surjective (h : GQ)
    have hrel := (ProPath.galK_rel Gieseking.yPt Gieseking.yPt h
      (ProPath.of (Gieseking.bBasis.gen Gieseking.yc i)) hσ).symm
    rw [← ProPath.of_symm] at hrel
    exact (ProPath.galK_rel Gieseking.yPt Gieseking.yPt h
      (ProPath.of (Gieseking.bBasis.gen Gieseking.yc i).symm) hσ).unique hrel
  rw [htrans, hsymm false, hsymm true]
  simp only [PathBasis.proBetti_trans, PathBasis.proBetti_symm]
  have hf0 : (Gieseking.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc false)))) [] = 1 :=
    Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have ht0 : (Gieseking.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc true)))) [] = 1 :=
    Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have hw (i j : Bool) :
      (Gieseking.bBasis.proBetti ℤ_[3] 2
          (ProPath.galK Gieseking.yPt Gieseking.yPt h (ProPath.of (Gieseking.bBasis.gen Gieseking.yc i)))) [j] =
        if i = j then 1 else 0 := by
    rw [hh.2, PathBasis.proBetti_of, PathBasis.betti_gen]
    simp [Series.X_apply, eq_comm]
  have hres := Gieseking.comm_series_eq hf0 (by simpa using hw false false) (by simpa using hw false true)
    ht0 (by simpa using hw true false) (by simpa using hw true true)
  simpa [Gieseking.C_comm, mul_assoc] using hres

lemma proBetti_galK_Cat_delta_fixed {h g : GK Catalan.K0}
    (hh : CatWeight1Fix h) (hg : CatWeight1Fix g) :
    Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt h (δ_Cat g)) =
      1 + c_Cat g • Catalan.C_comm := by
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj Catalan.p3)
      (Catalan.bBasis.gal 2 Catalan.yPt Catalan.yPt h)).val
  have hact (p : ProPath Catalan.yc Catalan.yc) :
      M *ᵥ (Catalan.bBasis.proBetti ℤ_[3] 2 p).coeff =
        (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Catalan.yPt Catalan.yPt h p)).coeff :=
    Catalan.bBasis.map_gal_proBetti 2 Catalan.yPt Catalan.yPt
      (ZHat.continuous_proj Catalan.p3) h p
  have h1 : M *ᵥ (1 : TWords ℤ_[3] Bool 2).coeff = (1 : TWords ℤ_[3] Bool 2).coeff := by
    have hrefl : ProPath.galK Catalan.yPt Catalan.yPt h (.refl Catalan.yc) = .refl Catalan.yc := by
      obtain ⟨σ, hσ⟩ := galRes_surjective (h : GQ)
      have hrel := ProPath.galK_rel Catalan.yPt Catalan.yPt h (.refl Catalan.yc) hσ
      exact hrel.unique (.refl fun r => by
        change σ (Catalan.yc r) = Catalan.yc r
        exact gk_fix h hσ (by change Catalan.ιK0 (Catalan.yPt r) ∈ Catalan.K0; exact (Catalan.yPt r).2))
    simpa [hrefl] using hact (.refl Catalan.yc)
  have h1C : M *ᵥ (1 - Catalan.C_comm).coeff = (1 - Catalan.C_comm).coeff := by
    have h2 := hact (.of Catalan.comm_yc)
    rw [PathBasis.proBetti_of, Catalan.betti_comm_yc, proBetti_galK_Cat_comm_fix hh] at h2
    exact h2
  have hC : M *ᵥ Catalan.C_comm.coeff = Catalan.C_comm.coeff := by
    have hsum : (1 - Catalan.C_comm : TWords ℤ_[3] Bool 2).coeff =
        (1 : TWords ℤ_[3] Bool 2).coeff - Catalan.C_comm.coeff := rfl
    rw [hsum, Matrix.mulVec_sub, h1] at h1C
    ext w
    have hw := congrFun h1C w
    dsimp at hw
    linear_combination -hw
  apply Series.coeff_injective
  rw [← hact (δ_Cat g), proBetti_δ_Cat hg]
  have hcoeff : (1 + c_Cat g • Catalan.C_comm : TWords ℤ_[3] Bool 2).coeff =
      (1 : TWords ℤ_[3] Bool 2).coeff + c_Cat g • Catalan.C_comm.coeff := rfl
  rw [hcoeff, Matrix.mulVec_add, Matrix.mulVec_smul, h1, hC]

lemma proBetti_galK_Gies_delta_fixed {h g : GK Gieseking.K0}
    (hh : GiesWeight1Fix h) (hg : GiesWeight1Fix g) :
    Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt h (δ_Gies g)) =
      1 + c_Gies g • Gieseking.C_comm := by
  let M : Matrix (Word Bool 2) (Word Bool 2) ℤ_[3] :=
    (Matrix.GeneralLinearGroup.map (ZHat.proj Gieseking.p3)
      (Gieseking.bBasis.gal 2 Gieseking.yPt Gieseking.yPt h)).val
  have hact (p : ProPath Gieseking.yc Gieseking.yc) :
      M *ᵥ (Gieseking.bBasis.proBetti ℤ_[3] 2 p).coeff =
        (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.galK Gieseking.yPt Gieseking.yPt h p)).coeff :=
    Gieseking.bBasis.map_gal_proBetti 2 Gieseking.yPt Gieseking.yPt
      (ZHat.continuous_proj Gieseking.p3) h p
  have h1 : M *ᵥ (1 : TWords ℤ_[3] Bool 2).coeff = (1 : TWords ℤ_[3] Bool 2).coeff := by
    have hrefl : ProPath.galK Gieseking.yPt Gieseking.yPt h (.refl Gieseking.yc) = .refl Gieseking.yc := by
      obtain ⟨σ, hσ⟩ := galRes_surjective (h : GQ)
      have hrel := ProPath.galK_rel Gieseking.yPt Gieseking.yPt h (.refl Gieseking.yc) hσ
      exact hrel.unique (.refl fun r => by
        change σ (Gieseking.yc r) = Gieseking.yc r
        exact gk_fix h hσ (by change Gieseking.ιK0 (Gieseking.yPt r) ∈ Gieseking.K0; exact (Gieseking.yPt r).2))
    simpa [hrefl] using hact (.refl Gieseking.yc)
  have h1C : M *ᵥ (1 - Gieseking.C_comm).coeff = (1 - Gieseking.C_comm).coeff := by
    have h2 := hact (.of Gieseking.comm_yc)
    rw [PathBasis.proBetti_of, Gieseking.betti_comm_yc, proBetti_galK_Gies_comm_fix hh] at h2
    exact h2
  have hC : M *ᵥ Gieseking.C_comm.coeff = Gieseking.C_comm.coeff := by
    have hsum : (1 - Gieseking.C_comm : TWords ℤ_[3] Bool 2).coeff =
        (1 : TWords ℤ_[3] Bool 2).coeff - Gieseking.C_comm.coeff := rfl
    rw [hsum, Matrix.mulVec_sub, h1] at h1C
    ext w
    have hw := congrFun h1C w
    dsimp at hw
    linear_combination -hw
  apply Series.coeff_injective
  rw [← hact (δ_Gies g), proBetti_δ_Gies hg]
  have hcoeff : (1 + c_Gies g • Gieseking.C_comm : TWords ℤ_[3] Bool 2).coeff =
      (1 : TWords ℤ_[3] Bool 2).coeff + c_Gies g • Gieseking.C_comm.coeff := rfl
  rw [hcoeff, Matrix.mulVec_add, Matrix.mulVec_smul, h1, hC]

lemma proBetti_galK_Cat_mul_step {h g : GK Catalan.K0}
    (hh : CatWeight1Fix h) (hg : CatWeight1Fix g) {d : ℤ_[3]}
    (ih : Catalan.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Catalan.xPt Catalan.yPt h (.of Catalan.gammaPath)) =
      Catalan.bBasis.proBetti ℤ_[3] 2 (.of Catalan.gammaPath) + d • Catalan.C_comm) :
    Catalan.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Catalan.xPt Catalan.yPt (h * g) (.of Catalan.gammaPath)) =
      Catalan.bBasis.proBetti ℤ_[3] 2 (.of Catalan.gammaPath) + (d + c_Cat g) • Catalan.C_comm := by
  rw [ProPath.galK_mul]
  have hstep : ProPath.galK Catalan.xPt Catalan.yPt g (ProPath.of Catalan.gammaPath) =
      (ProPath.of Catalan.gammaPath).trans (δ_Cat g) := by
    dsimp [δ_Cat]
    rw [← ProPath.trans_assoc (ProPath.of Catalan.gammaPath), ProPath.trans_symm, ProPath.refl_trans]
  rw [hstep, ProPath.galK_trans, PathBasis.proBetti_trans, ih, proBetti_galK_Cat_delta_fixed hh hg]
  have hC_ord : Catalan.C_comm.OrderGE 2 := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp [Catalan.C_comm]
    · simp [Catalan.C_comm]
    · simp at hl
  have hs_nil : (Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath)) [] = 1 :=
    Catalan.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have hmul_C : Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath) * Catalan.C_comm =
      Catalan.C_comm := by
    ext l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · simp [hC_ord [] (by simp)]
    · rw [Catalan.twords2_mul_word1, hC_ord [] (by simp), hC_ord [a] (by simp)]
      simp
    · rw [Catalan.twords2_mul_word2, hs_nil, hC_ord [] (by simp), hC_ord [b] (by simp)]
      ring
    · simp at hl
  have hmul_C_left : Catalan.C_comm * Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath) =
      Catalan.C_comm := by
    ext l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · simp [hC_ord [] (by simp)]
    · rw [Catalan.twords2_mul_word1, hC_ord [] (by simp), hC_ord [a] (by simp)]
      simp
    · rw [Catalan.twords2_mul_word2, hs_nil, hC_ord [] (by simp), hC_ord [a] (by simp)]
      ring
    · simp at hl
  have hC_sq : Catalan.C_comm * Catalan.C_comm = 0 :=
    (hC_ord.mul hC_ord).eq_zero (by simp)
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_smul_comm,
    smul_mul_assoc, hmul_C_left, smul_mul_assoc, hC_sq, smul_zero, smul_zero,
    add_zero, add_assoc, ← add_smul]

lemma proBetti_galK_Gies_mul_step {h g : GK Gieseking.K0}
    (hh : GiesWeight1Fix h) (hg : GiesWeight1Fix g) {d : ℤ_[3]}
    (ih : Gieseking.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Gieseking.xPt Gieseking.yPt h (.of Gieseking.gammaPath)) =
      Gieseking.bBasis.proBetti ℤ_[3] 2 (.of Gieseking.gammaPath) + d • Gieseking.C_comm) :
    Gieseking.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Gieseking.xPt Gieseking.yPt (h * g) (.of Gieseking.gammaPath)) =
      Gieseking.bBasis.proBetti ℤ_[3] 2 (.of Gieseking.gammaPath) + (d + c_Gies g) • Gieseking.C_comm := by
  rw [ProPath.galK_mul]
  have hstep : ProPath.galK Gieseking.xPt Gieseking.yPt g (ProPath.of Gieseking.gammaPath) =
      (ProPath.of Gieseking.gammaPath).trans (δ_Gies g) := by
    dsimp [δ_Gies]
    rw [← ProPath.trans_assoc (ProPath.of Gieseking.gammaPath), ProPath.trans_symm, ProPath.refl_trans]
  rw [hstep, ProPath.galK_trans, PathBasis.proBetti_trans, ih, proBetti_galK_Gies_delta_fixed hh hg]
  have hC_ord : Gieseking.C_comm.OrderGE 2 := by
    intro l hl
    rcases l with _ | ⟨a, _ | ⟨b, l'⟩⟩
    · simp [Gieseking.C_comm]
    · simp [Gieseking.C_comm]
    · simp at hl
  have hs_nil : (Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath)) [] = 1 :=
    Gieseking.bBasis.aug_proBetti (R := ℤ_[3]) (n := 2) _
  have hmul_C : Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath) * Gieseking.C_comm =
      Gieseking.C_comm := by
    ext l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · simp [hC_ord [] (by simp)]
    · rw [Gieseking.twords2_mul_word1, hC_ord [] (by simp), hC_ord [a] (by simp)]
      simp
    · rw [Gieseking.twords2_mul_word2, hs_nil, hC_ord [] (by simp), hC_ord [b] (by simp)]
      ring
    · simp at hl
  have hmul_C_left : Gieseking.C_comm * Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath) =
      Gieseking.C_comm := by
    ext l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · simp [hC_ord [] (by simp)]
    · rw [Gieseking.twords2_mul_word1, hC_ord [] (by simp), hC_ord [a] (by simp)]
      simp
    · rw [Gieseking.twords2_mul_word2, hs_nil, hC_ord [] (by simp), hC_ord [a] (by simp)]
      ring
    · simp at hl
  have hC_sq : Gieseking.C_comm * Gieseking.C_comm = 0 :=
    (hC_ord.mul hC_ord).eq_zero (by simp)
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_smul_comm,
    smul_mul_assoc, hmul_C_left, smul_mul_assoc, hC_sq, smul_zero, smul_zero,
    add_zero, add_assoc, ← add_smul]

theorem proBetti_galK_Cat_pow_mul (k₁ k₂ : ℕ) :
    Catalan.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Catalan.xPt Catalan.yPt (σ₁Cat ^ k₁ * σ₂Cat ^ k₂) (ProPath.of Catalan.gammaPath)) =
      Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath) +
        ((k₁ : ℤ_[3]) * c_Cat σ₁Cat + (k₂ : ℤ_[3]) * c_Cat σ₂Cat) • Catalan.C_comm := by
  have hleft : Catalan.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Catalan.xPt Catalan.yPt (σ₁Cat ^ k₁) (ProPath.of Catalan.gammaPath)) =
      Catalan.bBasis.proBetti ℤ_[3] 2 (ProPath.of Catalan.gammaPath) +
        ((k₁ : ℤ_[3]) * c_Cat σ₁Cat) • Catalan.C_comm := by
    induction k₁ with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      exact proBetti_Cat_galK_one Catalan.xPt Catalan.yPt (ProPath.of Catalan.gammaPath)
    | succ m ih =>
      rw [pow_succ]
      have hres := proBetti_galK_Cat_mul_step (catWeight1Fix_pow catWeight1Fix_σ₁ m)
        catWeight1Fix_σ₁ ih
      rw [hres]
      congr 1
      congr 1
      push_cast
      ring
  induction k₂ with
  | zero =>
    simpa only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] using hleft
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    have hfix : CatWeight1Fix (σ₁Cat ^ k₁ * σ₂Cat ^ m) :=
      catWeight1Fix_mul (catWeight1Fix_pow catWeight1Fix_σ₁ k₁)
        (catWeight1Fix_pow catWeight1Fix_σ₂ m)
    have hres := proBetti_galK_Cat_mul_step hfix catWeight1Fix_σ₂ ih
    rw [hres]
    congr 1
    congr 1
    push_cast
    ring

theorem proBetti_galK_Gies_pow_mul (k₁ k₂ : ℕ) :
    Gieseking.bBasis.proBetti ℤ_[3] 2
        (ProPath.galK Gieseking.xPt Gieseking.yPt (σ₁GK ^ k₁ * σ₂GK ^ k₂) (ProPath.of Gieseking.gammaPath)) =
      Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath) +
        ((k₁ : ℤ_[3]) * c_Gies σ₁GK + (k₂ : ℤ_[3]) * c_Gies σ₂GK) • Gieseking.C_comm := by
  have hleft : Gieseking.bBasis.proBetti ℤ_[3] 2
      (ProPath.galK Gieseking.xPt Gieseking.yPt (σ₁GK ^ k₁) (ProPath.of Gieseking.gammaPath)) =
      Gieseking.bBasis.proBetti ℤ_[3] 2 (ProPath.of Gieseking.gammaPath) +
        ((k₁ : ℤ_[3]) * c_Gies σ₁GK) • Gieseking.C_comm := by
    induction k₁ with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      exact proBetti_Gies_galK_one Gieseking.xPt Gieseking.yPt (ProPath.of Gieseking.gammaPath)
    | succ m ih =>
      rw [pow_succ]
      have hres := proBetti_galK_Gies_mul_step (giesWeight1Fix_pow giesWeight1Fix_σ₁ m)
        giesWeight1Fix_σ₁ ih
      rw [hres]
      congr 1
      congr 1
      push_cast
      ring
  induction k₂ with
  | zero =>
    simpa only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] using hleft
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    have hfix : GiesWeight1Fix (σ₁GK ^ k₁ * σ₂GK ^ m) :=
      giesWeight1Fix_mul (giesWeight1Fix_pow giesWeight1Fix_σ₁ k₁)
        (giesWeight1Fix_pow giesWeight1Fix_σ₂ m)
    have hres := proBetti_galK_Gies_mul_step hfix giesWeight1Fix_σ₂ ih
    rw [hres]
    congr 1
    congr 1
    push_cast
    ring

/-! ## Mod-3 Heisenberg monodromy: diagonal vanishing and off-diagonal nonvanishing -/

private lemma exp_two_pi_I_div_three :
    Complex.exp (2 * Real.pi * I / 3) = Catalan.zeta3 := by
  have h1 : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, Complex.exp_mul_I]
  have hc : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos]
    have h : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    rw [h]; push_cast; ring
  have hs : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin]
    have h : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [h]
  rw [hc, hs, Catalan.zeta3]
  push_cast; ring

private lemma cat_heis_gen_ab (q₀ : Catalan.heisEt.Fiber Catalan.yc) :
    let φ : ProPath Catalan.yc Catalan.yc → Catalan.UT3 :=
      fun p => (Catalan.heisFiberEquiv q₀).symm (Catalan.heisEt.tr p q₀)
    (φ (.of (Catalan.bBasis.gen Catalan.yc false))).a = 1 ∧
    (φ (.of (Catalan.bBasis.gen Catalan.yc false))).b = 0 ∧
    (φ (.of (Catalan.bBasis.gen Catalan.yc true))).a = 0 ∧
    (φ (.of (Catalan.bBasis.gen Catalan.yc true))).b = 1 := by
  intro φ
  have hφ_eq (p : ProPath Catalan.yc Catalan.yc) :
      Catalan.heisEt.tr p q₀ = Catalan.fiberCompAut q₀ (Catalan.heisAut (φ p)) :=
    ((Catalan.heisFiberEquiv q₀).apply_symm_apply _).symm
  have hζ_q0 : Catalan.heisToHom q₀ (algebraMap Catalan.K0 Catalan.HeisB Catalan.zeta3K0) =
      Catalan.zeta3 := by
    change Catalan.heisToHom q₀
      (algebraMap Catalan.line.R Catalan.HeisB (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0)) = _
    rw [Catalan.heisToHom_commutes, Sol.commutes]
    rfl
  have hpoly_false : Polynomial.eval₂ (algebraMap Catalan.line.R Catalan.HeisB) Catalan.uB
      (Catalan.kummerRoot false 1).poly = 0 := by
    change Polynomial.eval₂ (algebraMap Catalan.line.R Catalan.HeisB) Catalan.uB
      (Polynomial.X ^ (3 ^ 1) - Polynomial.C (poleUnit Catalan.poles false).val) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      show (3 ^ 1 : ℕ) = 3 by norm_num, Catalan.uB_pow_three, sub_self]
  let f_false : Catalan.kummerEt false 1 →ₐ[Catalan.line.R] Catalan.heisEt :=
    { toRingHom := AdjoinRoot.lift (algebraMap Catalan.line.R Catalan.HeisB) Catalan.uB hpoly_false
      commutes' := fun r => AdjoinRoot.lift_of _ }
  have hf_false_root : f_false (Catalan.kummerRoot false 1).root = Catalan.uB := by
    change AdjoinRoot.lift _ Catalan.uB hpoly_false (AdjoinRoot.root (Catalan.kummerRoot false 1).poly) = Catalan.uB
    exact AdjoinRoot.lift_root hpoly_false
  have hpoly_true : Polynomial.eval₂ (algebraMap Catalan.line.R Catalan.HeisB) (-Catalan.vB)
      (Catalan.kummerRoot true 1).poly = 0 := by
    change Polynomial.eval₂ (algebraMap Catalan.line.R Catalan.HeisB) (-Catalan.vB)
      (Polynomial.X ^ (3 ^ 1) - Polynomial.C (poleUnit Catalan.poles true).val) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      show (3 ^ 1 : ℕ) = 3 by norm_num, show (-Catalan.vB) ^ 3 = -(Catalan.vB ^ 3) by ring,
      Catalan.vB_pow_three, ← map_neg, neg_neg, sub_self]
  let f_true : Catalan.kummerEt true 1 →ₐ[Catalan.line.R] Catalan.heisEt :=
    { toRingHom := AdjoinRoot.lift (algebraMap Catalan.line.R Catalan.HeisB) (-Catalan.vB) hpoly_true
      commutes' := fun r => AdjoinRoot.lift_of _ }
  have hf_true_root : f_true (Catalan.kummerRoot true 1).root = -Catalan.vB := by
    change AdjoinRoot.lift _ (-Catalan.vB) hpoly_true (AdjoinRoot.root (Catalan.kummerRoot true 1).poly) =
      -Catalan.vB
    exact AdjoinRoot.lift_root hpoly_true
  have hu_tr (j : Bool) :
      Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀) Catalan.uB =
        Catalan.heisToHom q₀ Catalan.uB *
          Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
            iteratedIntegral (Catalan.bBasis.gen Catalan.yc j)
              [oneForm Catalan.ιK0 (poleDlog Catalan.poles false)]) := by
    have hcomp := FinEt.tr_comp f_false (.of (Catalan.bBasis.gen Catalan.yc j)) q₀
    have hval := congrArg (fun f : (Catalan.kummerEt false 1).Fiber Catalan.yc =>
      Catalan.kummerEval f) hcomp
    have htr := Catalan.kummerEt_tr_of false 1 (Catalan.bBasis.gen Catalan.yc j) (q₀.comp f_false)
    have hL : Catalan.kummerEval ((q₀.comp f_false).comp (AlgHom.id _ _)) =
        Catalan.heisToHom q₀ Catalan.uB := by
      change Catalan.heisToHom q₀ (f_false (Catalan.kummerRoot false 1).root) = _
      rw [hf_false_root]
    have hR : Catalan.kummerEval ((Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀).comp f_false) =
        Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀) Catalan.uB := by
      change Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀)
        (f_false (Catalan.kummerRoot false 1).root) = _
      rw [hf_false_root]
    have h0 : Catalan.kummerEval (q₀.comp f_false) = Catalan.heisToHom q₀ Catalan.uB := by
      change Catalan.heisToHom q₀ (f_false (Catalan.kummerRoot false 1).root) = _
      rw [hf_false_root]
    rw [← hR, ← hval, htr, h0]
  have hv_tr (j : Bool) :
      Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀) Catalan.vB =
        Catalan.heisToHom q₀ Catalan.vB *
          Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
            iteratedIntegral (Catalan.bBasis.gen Catalan.yc j)
              [oneForm Catalan.ιK0 (poleDlog Catalan.poles true)]) := by
    have hcomp := FinEt.tr_comp f_true (.of (Catalan.bBasis.gen Catalan.yc j)) q₀
    have hval := congrArg (fun f : (Catalan.kummerEt true 1).Fiber Catalan.yc =>
      Catalan.kummerEval f) hcomp
    have htr := Catalan.kummerEt_tr_of true 1 (Catalan.bBasis.gen Catalan.yc j) (q₀.comp f_true)
    have hR : Catalan.kummerEval ((Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀).comp f_true) =
        -Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀) Catalan.vB := by
      change Catalan.heisToHom (Catalan.heisEt.tr (.of (Catalan.bBasis.gen Catalan.yc j)) q₀)
        (f_true (Catalan.kummerRoot true 1).root) = _
      rw [hf_true_root, map_neg]
    have h0 : Catalan.kummerEval (q₀.comp f_true) = -Catalan.heisToHom q₀ Catalan.vB := by
      change Catalan.heisToHom q₀ (f_true (Catalan.kummerRoot true 1).root) = _
      rw [hf_true_root, map_neg]
    rw [hval, h0, hR] at htr
    linear_combination -htr
  have ha_eq (j : Bool) (c : ZMod 3)
      (hc : Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
        iteratedIntegral (Catalan.bBasis.gen Catalan.yc j)
          [oneForm Catalan.ιK0 (poleDlog Catalan.poles false)]) = Catalan.zeta3 ^ c.val) :
      (φ (.of (Catalan.bBasis.gen Catalan.yc j))).a = c := by
    have h1 := congrArg (fun f => Catalan.heisToHom f Catalan.uB)
      (hφ_eq (.of (Catalan.bBasis.gen Catalan.yc j)))
    rw [Catalan.fiberCompAut_apply, Catalan.heisAut_apply_uB, map_mul, map_pow, hζ_q0,
      hu_tr j, hc, mul_comm (Catalan.heisToHom q₀ Catalan.uB)] at h1
    exact Catalan.zeta3_zmod_pow_inj (mul_right_cancel₀ (Catalan.heis_fiber_uB_ne_zero q₀) h1.symm)
  have hb_eq (j : Bool) (c : ZMod 3)
      (hc : Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
        iteratedIntegral (Catalan.bBasis.gen Catalan.yc j)
          [oneForm Catalan.ιK0 (poleDlog Catalan.poles true)]) = Catalan.zeta3 ^ c.val) :
      (φ (.of (Catalan.bBasis.gen Catalan.yc j))).b = c := by
    have h1 := congrArg (fun f => Catalan.heisToHom f Catalan.vB)
      (hφ_eq (.of (Catalan.bBasis.gen Catalan.yc j)))
    rw [Catalan.fiberCompAut_apply, Catalan.heisAut_apply_vB, map_mul, map_pow, hζ_q0,
      hv_tr j, hc, mul_comm (Catalan.heisToHom q₀ Catalan.vB)] at h1
    exact Catalan.zeta3_zmod_pow_inj (mul_right_cancel₀ (Catalan.heis_fiber_vB_ne_zero q₀) h1.symm)
  have hexp_tate :
      Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) * tatePeriod) = Catalan.zeta3 ^ (1 : ZMod 3).val := by
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, ← exp_two_pi_I_div_three]
    congr 1
    simp [tatePeriod]
    ring
  refine ⟨ha_eq false 1 ?_, hb_eq false 0 ?_, ha_eq true 0 ?_, hb_eq true 1 ?_⟩
  · rw [Catalan.bBasis_gen_integral Catalan.yc false false]; simpa using hexp_tate
  · rw [Catalan.bBasis_gen_integral Catalan.yc true false]; simp [ZMod.val_zero]
  · rw [Catalan.bBasis_gen_integral Catalan.yc false true]; simp [ZMod.val_zero]
  · rw [Catalan.bBasis_gen_integral Catalan.yc true true]; simpa using hexp_tate

private lemma gies_heis_gen_ab (q₀ : Gieseking.heisEt.Fiber Gieseking.yc) :
    let φ : ProPath Gieseking.yc Gieseking.yc → Gieseking.UT3 :=
      fun p => (Gieseking.heisFiberEquiv q₀).symm (Gieseking.heisEt.tr p q₀)
    (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))).a = 1 ∧
    (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))).b = 0 ∧
    (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))).a = 0 ∧
    (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))).b = 1 := by
  intro φ
  have hφ_eq (p : ProPath Gieseking.yc Gieseking.yc) :
      Gieseking.heisEt.tr p q₀ = Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ p)) :=
    ((Gieseking.heisFiberEquiv q₀).apply_symm_apply _).symm
  have hζ_q0 : Gieseking.heisToHom q₀ (algebraMap Gieseking.K0 Gieseking.HeisB Gieseking.zeta3K0) =
      Gieseking.zeta3 := by
    change Gieseking.heisToHom q₀
      (algebraMap Gieseking.line.R Gieseking.HeisB
        (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0)) = _
    rw [Gieseking.heisToHom_commutes, Sol.commutes]
    rfl
  have hpoly_false : Polynomial.eval₂ (algebraMap Gieseking.line.R Gieseking.HeisB) Gieseking.uB
      (Gieseking.kummerRoot false 1).poly = 0 := by
    change Polynomial.eval₂ (algebraMap Gieseking.line.R Gieseking.HeisB) Gieseking.uB
      (Polynomial.X ^ (3 ^ 1) - Polynomial.C (poleUnit Gieseking.poles false).val) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      show (3 ^ 1 : ℕ) = 3 by norm_num, Gieseking.uB_pow_three, sub_self]
  let f_false : Gieseking.kummerEt false 1 →ₐ[Gieseking.line.R] Gieseking.heisEt :=
    { toRingHom := AdjoinRoot.lift (algebraMap Gieseking.line.R Gieseking.HeisB) Gieseking.uB hpoly_false
      commutes' := fun r => AdjoinRoot.lift_of _ }
  have hf_false_root : f_false (Gieseking.kummerRoot false 1).root = Gieseking.uB := by
    change AdjoinRoot.lift _ Gieseking.uB hpoly_false
      (AdjoinRoot.root (Gieseking.kummerRoot false 1).poly) = Gieseking.uB
    exact AdjoinRoot.lift_root hpoly_false
  have hpoly_true : Polynomial.eval₂ (algebraMap Gieseking.line.R Gieseking.HeisB) (-Gieseking.vB)
      (Gieseking.kummerRoot true 1).poly = 0 := by
    change Polynomial.eval₂ (algebraMap Gieseking.line.R Gieseking.HeisB) (-Gieseking.vB)
      (Polynomial.X ^ (3 ^ 1) - Polynomial.C (poleUnit Gieseking.poles true).val) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      show (3 ^ 1 : ℕ) = 3 by norm_num,
      show (-Gieseking.vB) ^ 3 = -(Gieseking.vB ^ 3) by ring,
      Gieseking.vB_pow_three, ← map_neg, neg_neg, sub_self]
  let f_true : Gieseking.kummerEt true 1 →ₐ[Gieseking.line.R] Gieseking.heisEt :=
    { toRingHom := AdjoinRoot.lift (algebraMap Gieseking.line.R Gieseking.HeisB) (-Gieseking.vB) hpoly_true
      commutes' := fun r => AdjoinRoot.lift_of _ }
  have hf_true_root : f_true (Gieseking.kummerRoot true 1).root = -Gieseking.vB := by
    change AdjoinRoot.lift _ (-Gieseking.vB) hpoly_true
      (AdjoinRoot.root (Gieseking.kummerRoot true 1).poly) = -Gieseking.vB
    exact AdjoinRoot.lift_root hpoly_true
  have hu_tr (j : Bool) :
      Gieseking.heisToHom (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀)
          Gieseking.uB =
        Gieseking.heisToHom q₀ Gieseking.uB *
          Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
            iteratedIntegral (Gieseking.bBasis.gen Gieseking.yc j)
              [oneForm Gieseking.ιK0 (poleDlog Gieseking.poles false)]) := by
    have hcomp := FinEt.tr_comp f_false (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀
    have hval := congrArg (fun f : (Gieseking.kummerEt false 1).Fiber Gieseking.yc =>
      Gieseking.kummerEval f) hcomp
    have htr := Gieseking.kummerEt_tr_of false 1 (Gieseking.bBasis.gen Gieseking.yc j) (q₀.comp f_false)
    have hR : Gieseking.kummerEval
        ((Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀).comp f_false) =
        Gieseking.heisToHom
          (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀) Gieseking.uB := by
      change Gieseking.heisToHom
        (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀)
        (f_false (Gieseking.kummerRoot false 1).root) = _
      rw [hf_false_root]
    have h0 : Gieseking.kummerEval (q₀.comp f_false) = Gieseking.heisToHom q₀ Gieseking.uB := by
      change Gieseking.heisToHom q₀ (f_false (Gieseking.kummerRoot false 1).root) = _
      rw [hf_false_root]
    rw [← hR, ← hval, htr, h0]
  have hv_tr (j : Bool) :
      Gieseking.heisToHom (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀)
          Gieseking.vB =
        Gieseking.heisToHom q₀ Gieseking.vB *
          Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
            iteratedIntegral (Gieseking.bBasis.gen Gieseking.yc j)
              [oneForm Gieseking.ιK0 (poleDlog Gieseking.poles true)]) := by
    have hcomp := FinEt.tr_comp f_true (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀
    have hval := congrArg (fun f : (Gieseking.kummerEt true 1).Fiber Gieseking.yc =>
      Gieseking.kummerEval f) hcomp
    have htr := Gieseking.kummerEt_tr_of true 1 (Gieseking.bBasis.gen Gieseking.yc j) (q₀.comp f_true)
    have hR : Gieseking.kummerEval
        ((Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀).comp f_true) =
        -Gieseking.heisToHom
          (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀) Gieseking.vB := by
      change Gieseking.heisToHom
        (Gieseking.heisEt.tr (.of (Gieseking.bBasis.gen Gieseking.yc j)) q₀)
        (f_true (Gieseking.kummerRoot true 1).root) = _
      rw [hf_true_root, map_neg]
    have h0 : Gieseking.kummerEval (q₀.comp f_true) = -Gieseking.heisToHom q₀ Gieseking.vB := by
      change Gieseking.heisToHom q₀ (f_true (Gieseking.kummerRoot true 1).root) = _
      rw [hf_true_root, map_neg]
    rw [hval, h0, hR] at htr
    linear_combination -htr
  have ha_eq (j : Bool) (c : ZMod 3)
      (hc : Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
        iteratedIntegral (Gieseking.bBasis.gen Gieseking.yc j)
          [oneForm Gieseking.ιK0 (poleDlog Gieseking.poles false)]) = Gieseking.zeta3 ^ c.val) :
      (φ (.of (Gieseking.bBasis.gen Gieseking.yc j))).a = c := by
    have h1 := congrArg (fun f => Gieseking.heisToHom f Gieseking.uB)
      (hφ_eq (.of (Gieseking.bBasis.gen Gieseking.yc j)))
    rw [Gieseking.fiberCompAut_apply, Gieseking.heisAut_apply_uB, map_mul, map_pow, hζ_q0,
      hu_tr j, hc, mul_comm (Gieseking.heisToHom q₀ Gieseking.uB)] at h1
    exact Gieseking.zeta3_zmod_pow_inj (mul_right_cancel₀ (Gieseking.heis_fiber_uB_ne_zero q₀) h1.symm)
  have hb_eq (j : Bool) (c : ZMod 3)
      (hc : Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) *
        iteratedIntegral (Gieseking.bBasis.gen Gieseking.yc j)
          [oneForm Gieseking.ιK0 (poleDlog Gieseking.poles true)]) = Gieseking.zeta3 ^ c.val) :
      (φ (.of (Gieseking.bBasis.gen Gieseking.yc j))).b = c := by
    have h1 := congrArg (fun f => Gieseking.heisToHom f Gieseking.vB)
      (hφ_eq (.of (Gieseking.bBasis.gen Gieseking.yc j)))
    rw [Gieseking.fiberCompAut_apply, Gieseking.heisAut_apply_vB, map_mul, map_pow, hζ_q0,
      hv_tr j, hc, mul_comm (Gieseking.heisToHom q₀ Gieseking.vB)] at h1
    exact Gieseking.zeta3_zmod_pow_inj (mul_right_cancel₀ (Gieseking.heis_fiber_vB_ne_zero q₀) h1.symm)
  have hexp_tate :
      Complex.exp ((1 / ((3 ^ 1 : ℕ) : ℂ)) * tatePeriod) = Gieseking.zeta3 ^ (1 : ZMod 3).val := by
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, ← zeta3_eq, ← exp_two_pi_I_div_three]
    congr 1
    simp [tatePeriod]
    ring
  refine ⟨ha_eq false 1 ?_, hb_eq false 0 ?_, ha_eq true 0 ?_, hb_eq true 1 ?_⟩
  · rw [Gieseking.bBasis_gen_integral Gieseking.yc false false]; simpa using hexp_tate
  · rw [Gieseking.bBasis_gen_integral Gieseking.yc true false]; simp [ZMod.val_zero]
  · rw [Gieseking.bBasis_gen_integral Gieseking.yc false true]; simp [ZMod.val_zero]
  · rw [Gieseking.bBasis_gen_integral Gieseking.yc true true]; simpa using hexp_tate

private lemma build_Cat_p0_fix (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w) :
    ∃ p₀ : Catalan.heisEt.Fiber Catalan.xc,
      Sol.conj σ (sigma_Cat_xc σ hK0) p₀ = p₀ := by
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ) (by
    have hnat : (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
    decide)
  have hv₀_pow : v₀ ^ 3 = 2 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hv₀
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 3 - Polynomial.C Catalan.zeta3 : Polynomial ℂ) (by
    have hnat : (Polynomial.X ^ 3 - Polynomial.C Catalan.zeta3 : Polynomial ℂ).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
    decide)
  have hw₀_pow : w₀ ^ 3 = Catalan.zeta3 := by
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using hw₀
  letI : Algebra Catalan.line.R ℂ := Catalan.xc.toRingHom.toAlgebra
  let p0₁ : Catalan.HeisA1 →ₐ[Catalan.line.R] ℂ :=
    Catalan.liftA1 (-1 : ℂ) (by
      change (-1 : ℂ) ^ 3 = Catalan.xc (poleUnit Catalan.poles false).val
      rw [poleUnit_val, map_sub, Catalan.xc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero]
      norm_num)
  let p0₂ : Catalan.HeisA2 →ₐ[Catalan.line.R] ℂ :=
    Catalan.liftA2 p0₁ v₀ (by
      rw [p0₁.commutes]
      change v₀ ^ 3 = Catalan.xc (-(poleUnit Catalan.poles true).val)
      rw [map_neg, poleUnit_val, map_sub, Catalan.xc_t, Sol.commutes, Catalan.poles_true,
        map_one, hv₀_pow]
      norm_num)
  have hw₀_eq : w₀ ^ 3 = p0₂ Catalan.heisBaseUnit.val := by
    have hp2_u : p0₂ Catalan.u2 = -1 := by
      dsimp only [p0₂, Catalan.u2]
      rw [Catalan.liftA2_algebraMap]
      exact Catalan.liftA1_u1 _ _
    have hp2_ζ : p0₂ (algebraMap Catalan.K0 Catalan.HeisA2 Catalan.zeta3K0) = Catalan.zeta3 := by
      change p0₂ (algebraMap Catalan.line.R Catalan.HeisA2
        (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0)) = _
      rw [p0₂.commutes]
      change Catalan.xc (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0) = _
      rw [Sol.commutes]; rfl
    have hA2 : Catalan.heisBaseUnit.val *
        (1 - algebraMap Catalan.K0 Catalan.HeisA2 Catalan.zeta3K0 ^ 2 * Catalan.u2) =
        1 - algebraMap Catalan.K0 Catalan.HeisA2 Catalan.zeta3K0 * Catalan.u2 := by
      dsimp [Catalan.heisBaseUnit]
      change Catalan.isUnit_one_sub_zeta3_u2.unit.val *
        (Catalan.isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
        Catalan.isUnit_one_sub_zeta3_sq_u2.unit.val = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
    have hmap := congrArg p0₂ hA2
    simp only [map_mul, map_sub, map_one, map_pow, hp2_u, hp2_ζ] at hmap
    have hd : 1 - Catalan.zeta3 ^ 2 * (-1 : ℂ) ≠ 0 := by
      intro h0
      have h1 : Catalan.zeta3 = 0 := by linear_combination -h0 + Catalan.zeta3_sq_add
      have h3 := Catalan.zeta3_cubed; rw [h1] at h3; norm_num at h3
    apply mul_right_cancel₀ hd
    calc w₀ ^ 3 * (1 - Catalan.zeta3 ^ 2 * (-1 : ℂ))
        = Catalan.zeta3 * (1 - Catalan.zeta3 ^ 2 * (-1 : ℂ)) := by rw [hw₀_pow]
      _ = Catalan.zeta3 + Catalan.zeta3 ^ 3 := by ring
      _ = Catalan.zeta3 + 1 := by rw [Catalan.zeta3_cubed]
      _ = 1 - Catalan.zeta3 * (-1 : ℂ) := by ring
      _ = p0₂ Catalan.heisBaseUnit.val * (1 - Catalan.zeta3 ^ 2 * (-1 : ℂ)) := hmap.symm
  let p₀ : Catalan.heisEt.Fiber Catalan.xc :=
    Catalan.heisToFiber
      ⟨(Catalan.liftB p0₂ w₀ hw₀_eq).toRingHom, (Catalan.liftB p0₂ w₀ hw₀_eq).commutes⟩
  refine ⟨p₀, ?_⟩
  have hp₀_u : Catalan.heisToHom p₀ Catalan.uB = -1 := by
    change Catalan.liftB p0₂ w₀ hw₀_eq Catalan.uB = -1
    dsimp only [p0₂]
    rw [Catalan.liftB_uB]
    exact Catalan.liftA1_u1 _ _
  have hp₀_v : Catalan.heisToHom p₀ Catalan.vB = v₀ := Catalan.liftB_vB p0₁ v₀ _ w₀ hw₀_eq
  have hp₀_w : Catalan.heisToHom p₀ Catalan.wB = w₀ := Catalan.liftB_wB p0₂ w₀ hw₀_eq
  apply Catalan.sol_heis_algHom_ext
  · change σ (Catalan.heisToHom p₀ Catalan.uB) = Catalan.heisToHom p₀ Catalan.uB
    rw [hp₀_u, map_neg, map_one]
  · change σ (Catalan.heisToHom p₀ Catalan.vB) = Catalan.heisToHom p₀ Catalan.vB
    rw [hp₀_v]; exact h2 1 v₀ hv₀_pow
  · change σ (Catalan.heisToHom p₀ Catalan.wB) = Catalan.heisToHom p₀ Catalan.wB
    rw [hp₀_w]
    have hw9 : w₀ ^ (3 ^ 2) = 1 := by
      rw [show 3 ^ 2 = 3 * 3 by decide, pow_mul, hw₀_pow, Catalan.zeta3_cubed]
    exact hμ 2 w₀ hw9

private lemma build_Gies_p0_fix (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (h2 : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 2 → σ w = w) :
    ∃ p₀ : Gieseking.heisEt.Fiber Gieseking.xc,
      Sol.conj σ (sigma_Gies_xc σ hK0) p₀ = p₀ := by
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ) (by
    have hnat : (Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) : Polynomial ℂ).natDegree = 3 :=
      Polynomial.natDegree_X_pow_sub_C
    rw [Polynomial.degree_eq_natDegree (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnat; omega), hnat]
    decide)
  have hv₀_pow : v₀ ^ 3 = 2 := by simpa [Polynomial.IsRoot.def, sub_eq_zero] using hv₀
  let w₀ : ℂ := Gieseking.zeta9
  have hw₀_pow : w₀ ^ 3 = Gieseking.zeta3 := rfl
  letI : Algebra Gieseking.line.R ℂ := Gieseking.xc.toRingHom.toAlgebra
  let p0₁ : Gieseking.HeisA1 →ₐ[Gieseking.line.R] ℂ :=
    Gieseking.liftA1 (-1 : ℂ) (by
      change (-1 : ℂ) ^ 3 = Gieseking.xc (poleUnit Gieseking.poles false).val
      rw [poleUnit_val, map_sub, Gieseking.xc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero]
      norm_num)
  let p0₂ : Gieseking.HeisA2 →ₐ[Gieseking.line.R] ℂ :=
    Gieseking.liftA2 p0₁ v₀ (by
      rw [p0₁.commutes]
      change v₀ ^ 3 = Gieseking.xc (-(poleUnit Gieseking.poles true).val)
      rw [map_neg, poleUnit_val, map_sub, Gieseking.xc_t, Sol.commutes, Gieseking.poles_true,
        map_one, hv₀_pow]
      norm_num)
  have hw₀_eq : w₀ ^ 3 = p0₂ Gieseking.heisBaseUnit.val := by
    have hp2_u : p0₂ Gieseking.u2 = -1 := by
      dsimp only [p0₂, Gieseking.u2]
      rw [Gieseking.liftA2_algebraMap]
      exact Gieseking.liftA1_u1 _ _
    have hp2_ζ : p0₂ (algebraMap Gieseking.K0 Gieseking.HeisA2 Gieseking.zeta3K0) = Gieseking.zeta3 := by
      change p0₂ (algebraMap Gieseking.line.R Gieseking.HeisA2
        (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0)) = _
      rw [p0₂.commutes]
      change Gieseking.xc (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0) = _
      rw [Sol.commutes]; rfl
    have hA2 : Gieseking.heisBaseUnit.val *
        (1 - algebraMap Gieseking.K0 Gieseking.HeisA2 Gieseking.zeta3K0 ^ 2 * Gieseking.u2) =
        1 - algebraMap Gieseking.K0 Gieseking.HeisA2 Gieseking.zeta3K0 * Gieseking.u2 := by
      dsimp [Gieseking.heisBaseUnit]
      change Gieseking.isUnit_one_sub_zeta3_u2.unit.val *
        (Gieseking.isUnit_one_sub_zeta3_sq_u2.unit⁻¹).val *
        Gieseking.isUnit_one_sub_zeta3_sq_u2.unit.val = _
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; rfl
    have hmap := congrArg p0₂ hA2
    simp only [map_mul, map_sub, map_one, map_pow, hp2_u, hp2_ζ] at hmap
    have hd : 1 - Gieseking.zeta3 ^ 2 * (-1 : ℂ) ≠ 0 := by
      intro h0
      have h1 : Gieseking.zeta3 = 0 := by linear_combination -h0 + Gieseking.zeta3_sq_add
      have h3 := Gieseking.zeta3_cubed; rw [h1] at h3; norm_num at h3
    apply mul_right_cancel₀ hd
    calc w₀ ^ 3 * (1 - Gieseking.zeta3 ^ 2 * (-1 : ℂ))
        = Gieseking.zeta3 * (1 - Gieseking.zeta3 ^ 2 * (-1 : ℂ)) := by rw [hw₀_pow]
      _ = Gieseking.zeta3 + Gieseking.zeta3 ^ 3 := by ring
      _ = Gieseking.zeta3 + 1 := by rw [Gieseking.zeta3_cubed]
      _ = 1 - Gieseking.zeta3 * (-1 : ℂ) := by ring
      _ = p0₂ Gieseking.heisBaseUnit.val * (1 - Gieseking.zeta3 ^ 2 * (-1 : ℂ)) := hmap.symm
  let p₀ : Gieseking.heisEt.Fiber Gieseking.xc :=
    Gieseking.heisToFiber
      ⟨(Gieseking.liftB p0₂ w₀ hw₀_eq).toRingHom, (Gieseking.liftB p0₂ w₀ hw₀_eq).commutes⟩
  refine ⟨p₀, ?_⟩
  have hp₀_u : Gieseking.heisToHom p₀ Gieseking.uB = -1 := by
    change Gieseking.liftB p0₂ w₀ hw₀_eq Gieseking.uB = -1
    dsimp only [p0₂]
    rw [Gieseking.liftB_uB]
    exact Gieseking.liftA1_u1 _ _
  have hp₀_v : Gieseking.heisToHom p₀ Gieseking.vB = v₀ := Gieseking.liftB_vB p0₁ v₀ _ w₀ hw₀_eq
  have hp₀_w : Gieseking.heisToHom p₀ Gieseking.wB = w₀ := Gieseking.liftB_wB p0₂ w₀ hw₀_eq
  apply Gieseking.sol_heis_algHom_ext
  · change σ (Gieseking.heisToHom p₀ Gieseking.uB) = Gieseking.heisToHom p₀ Gieseking.uB
    rw [hp₀_u, map_neg, map_one]
  · change σ (Gieseking.heisToHom p₀ Gieseking.vB) = Gieseking.heisToHom p₀ Gieseking.vB
    rw [hp₀_v]; exact h2 1 v₀ hv₀_pow
  · change σ (Gieseking.heisToHom p₀ Gieseking.wB) = Gieseking.heisToHom p₀ Gieseking.wB
    rw [hp₀_w]
    exact hK0 Gieseking.zeta9 Gieseking.zeta9_mem_K0

private lemma cat_X_aut_step (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Catalan.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (h1mI : ∀ (n : ℕ) (w : ℂ), w ^ (3 ^ n) = 1 - I → σ w = w)
    (q : Catalan.heisEt.Fiber Catalan.yc)
    (hq : σ (Catalan.heisToHom q Catalan.wB) = Catalan.heisToHom q Catalan.wB)
    (k : ℕ) :
    σ (Catalan.heisToHom (Catalan.fiberCompAut q (Catalan.X_aut ^ k)) Catalan.wB) =
      Catalan.heisToHom (Catalan.fiberCompAut q (Catalan.X_aut ^ k)) Catalan.wB := by
  induction k with
  | zero => simpa [Catalan.fiberCompAut_one] using hq
  | succ k ih =>
    let qk : Catalan.heisEt.Fiber Catalan.yc := Catalan.fiberCompAut q (Catalan.X_aut ^ k)
    have hqk_u : σ (Catalan.heisToHom qk Catalan.uB) = Catalan.heisToHom qk Catalan.uB := by
      have h1 : (Catalan.heisToHom qk Catalan.uB) ^ 3 = I := by
        rw [← map_pow, Catalan.uB_pow_three, Catalan.heisToHom_commutes, poleUnit_val, map_sub,
          Catalan.yc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero]
      exact sigma_I_pow_root σ hK0 hμ 1 h1
    have hqk_v : σ (Catalan.heisToHom qk Catalan.vB) = Catalan.heisToHom qk Catalan.vB := by
      have h1 : (Catalan.heisToHom qk Catalan.vB) ^ 3 = 1 - I := by
        rw [← map_pow, Catalan.vB_pow_three, Catalan.heisToHom_commutes, map_neg, poleUnit_val,
          map_sub, Catalan.yc_t, Sol.commutes, Catalan.poles_true, map_one]
        ring
      exact h1mI 1 _ h1
    have hqkv_inv : Catalan.heisToHom qk Catalan.isUnit_vB.unit⁻¹.val =
        (Catalan.heisToHom qk Catalan.vB)⁻¹ := by
      apply mul_right_cancel₀ (Catalan.heis_fiber_vB_ne_zero qk)
      rw [← map_mul, show Catalan.isUnit_vB.unit⁻¹.val * Catalan.vB = 1 from
        Catalan.isUnit_vB.unit.inv_mul, map_one, inv_mul_cancel₀ (Catalan.heis_fiber_vB_ne_zero qk)]
    have hqk_ζ : Catalan.heisToHom qk (algebraMap Catalan.K0 Catalan.HeisB Catalan.zeta3K0) =
        Catalan.zeta3 := by
      change Catalan.heisToHom qk
        (algebraMap Catalan.line.R Catalan.HeisB (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0)) = _
      rw [Catalan.heisToHom_commutes, Sol.commutes]; rfl
    have hsucc : Catalan.heisToHom (Catalan.fiberCompAut q (Catalan.X_aut ^ (k + 1))) Catalan.wB =
        (1 - Catalan.zeta3 ^ 2 * Catalan.heisToHom qk Catalan.uB) *
          (Catalan.heisToHom qk Catalan.vB)⁻¹ * Catalan.heisToHom qk Catalan.wB := by
      rw [pow_succ, Catalan.fiberCompAut_mul, Catalan.fiberCompAut_apply]
      change Catalan.heisToHom qk (Catalan.X_hom Catalan.wB) = _
      rw [Catalan.X_hom_w, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, hqk_ζ, hqkv_inv]
    rw [hsucc, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, map_inv₀,
      hK0 Catalan.zeta3 Catalan.zeta3_mem_K0, hqk_u, hqk_v, ih]

private lemma gies_X_aut_step (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hK0 : ∀ x ∈ Gieseking.K0, σ x = x)
    (hμ : ∀ (n : ℕ) (ζ : ℂ), ζ ^ (3 ^ n) = 1 → σ ζ = ζ)
    (q : Gieseking.heisEt.Fiber Gieseking.yc)
    (hq : σ (Gieseking.heisToHom q Gieseking.wB) = Gieseking.heisToHom q Gieseking.wB)
    (k : ℕ) :
    σ (Gieseking.heisToHom (Gieseking.fiberCompAut q (Gieseking.X_aut ^ k)) Gieseking.wB) =
      Gieseking.heisToHom (Gieseking.fiberCompAut q (Gieseking.X_aut ^ k)) Gieseking.wB := by
  induction k with
  | zero => simpa [Gieseking.fiberCompAut_one] using hq
  | succ k ih =>
    let qk : Gieseking.heisEt.Fiber Gieseking.yc := Gieseking.fiberCompAut q (Gieseking.X_aut ^ k)
    have hqk_u : σ (Gieseking.heisToHom qk Gieseking.uB) = Gieseking.heisToHom qk Gieseking.uB := by
      have h1 : (Gieseking.heisToHom qk Gieseking.uB) ^ 3 = Gieseking.ptZeta6Val := by
        rw [← map_pow, Gieseking.uB_pow_three, Gieseking.heisToHom_commutes, poleUnit_val, map_sub,
          Gieseking.yc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero]
      exact sigma_ptZeta6_pow_root σ hμ 1 h1
    have hqk_v : σ (Gieseking.heisToHom qk Gieseking.vB) = Gieseking.heisToHom qk Gieseking.vB := by
      have h1 : (Gieseking.heisToHom qk Gieseking.vB) ^ 3 = 1 - Gieseking.ptZeta6Val := by
        rw [← map_pow, Gieseking.vB_pow_three, Gieseking.heisToHom_commutes, map_neg, poleUnit_val,
          map_sub, Gieseking.yc_t, Sol.commutes, Gieseking.poles_true, map_one]
        ring
      exact sigma_one_sub_ptZeta6_pow_root σ hμ 1 h1
    have hqkv_inv : Gieseking.heisToHom qk Gieseking.isUnit_vB.unit⁻¹.val =
        (Gieseking.heisToHom qk Gieseking.vB)⁻¹ := by
      apply mul_right_cancel₀ (Gieseking.heis_fiber_vB_ne_zero qk)
      rw [← map_mul, show Gieseking.isUnit_vB.unit⁻¹.val * Gieseking.vB = 1 from
        Gieseking.isUnit_vB.unit.inv_mul, map_one, inv_mul_cancel₀ (Gieseking.heis_fiber_vB_ne_zero qk)]
    have hqk_ζ : Gieseking.heisToHom qk (algebraMap Gieseking.K0 Gieseking.HeisB Gieseking.zeta3K0) =
        Gieseking.zeta3 := by
      change Gieseking.heisToHom qk
        (algebraMap Gieseking.line.R Gieseking.HeisB
          (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0)) = _
      rw [Gieseking.heisToHom_commutes, Sol.commutes]; rfl
    have hsucc : Gieseking.heisToHom (Gieseking.fiberCompAut q (Gieseking.X_aut ^ (k + 1))) Gieseking.wB =
        (1 - Gieseking.zeta3 ^ 2 * Gieseking.heisToHom qk Gieseking.uB) *
          (Gieseking.heisToHom qk Gieseking.vB)⁻¹ * Gieseking.heisToHom qk Gieseking.wB := by
      rw [pow_succ, Gieseking.fiberCompAut_mul, Gieseking.fiberCompAut_apply]
      change Gieseking.heisToHom qk (Gieseking.X_hom Gieseking.wB) = _
      rw [Gieseking.X_hom_w, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, hqk_ζ, hqkv_inv]
    rw [hsucc, map_mul, map_mul, map_sub, map_one, map_mul, map_pow, map_inv₀,
      hK0 Gieseking.zeta3 Gieseking.zeta3_mem_K0, hqk_u, hqk_v, ih]

private lemma cat_choose_a_alphaI (q₀ : Catalan.heisEt.Fiber Catalan.yc) :
    ∃ a : ZMod 3,
      (Catalan.heisToHom (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)) Catalan.wB) ^ 3 =
        Catalan.alphaI := by
  have hqu_pow : (Catalan.heisToHom q₀ Catalan.uB / (-I)) ^ 3 = 1 := by
    have h1 : (Catalan.heisToHom q₀ Catalan.uB) ^ 3 = I := by
      rw [← map_pow, Catalan.uB_pow_three, Catalan.heisToHom_commutes, poleUnit_val, map_sub,
        Catalan.yc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero]
    have h2 : (-I : ℂ) ^ 3 = I := by
      calc (-I : ℂ) ^ 3 = -(I * I ^ 2) := by ring
        _ = I := by rw [I_sq]; ring
    rw [div_pow, h1, h2, div_self Complex.I_ne_zero]
  obtain ⟨r, hr⟩ := Catalan.eq_zeta3_pow_zmod hqu_pow
  let a : ZMod 3 := -r
  refine ⟨a, ?_⟩
  let q₁ : Catalan.heisEt.Fiber Catalan.yc := Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)
  have hq₁_u : Catalan.heisToHom q₁ Catalan.uB = -I := by
    have ha' : Catalan.X_aut ^ a.val = Catalan.heisAut ⟨a, 0, 0⟩ := by
      change Catalan.X_aut ^ a.val =
        Catalan.Z_aut ^ (0 : ZMod 3).val * Catalan.Y_aut ^ (0 : ZMod 3).val * Catalan.X_aut ^ a.val
      simp [ZMod.val_zero]
    change Catalan.heisToHom (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)) Catalan.uB = -I
    rw [ha', Catalan.fiberCompAut_apply, Catalan.heisAut_apply_uB, map_mul, map_pow]
    have hζ_q0 : Catalan.heisToHom q₀ (algebraMap Catalan.K0 Catalan.HeisB Catalan.zeta3K0) =
        Catalan.zeta3 := by
      change Catalan.heisToHom q₀
        (algebraMap Catalan.line.R Catalan.HeisB (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0)) = _
      rw [Catalan.heisToHom_commutes, Sol.commutes]; rfl
    rw [hζ_q0, (div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)).mp hr]
    calc Catalan.zeta3 ^ a.val * (Catalan.zeta3 ^ r.val * -I)
        = (Catalan.zeta3 ^ a.val * Catalan.zeta3 ^ r.val) * -I := by ring
      _ = Catalan.zeta3 ^ (a.val + r.val) * -I := by rw [pow_add]
      _ = 1 * -I := by
        have hdiv : 3 ∣ a.val + r.val := Nat.dvd_of_mod_eq_zero (by rw [← ZMod.val_add]; simp [a])
        obtain ⟨m, hm⟩ := hdiv
        rw [hm, pow_mul, Catalan.zeta3_cubed, one_pow]
      _ = -I := one_mul _
  have hmul := congrArg (Catalan.heisToHom q₁) Catalan.wB_pow_three
  have hζ_q1 : Catalan.heisToHom q₁ (algebraMap Catalan.K0 Catalan.HeisB Catalan.zeta3K0) =
      Catalan.zeta3 := by
    change Catalan.heisToHom q₁
      (algebraMap Catalan.line.R Catalan.HeisB (algebraMap Catalan.K0 Catalan.line.R Catalan.zeta3K0)) = _
    rw [Catalan.heisToHom_commutes, Sol.commutes]; rfl
  simp only [map_mul, map_sub, map_one, map_pow, hζ_q1, hq₁_u] at hmul
  rw [show (1 - Catalan.zeta3 ^ 2 * (-I)) = 1 + I * Catalan.zeta3 ^ 2 by ring,
    show (1 - Catalan.zeta3 * (-I)) = 1 + I * Catalan.zeta3 by ring] at hmul
  unfold Catalan.alphaI
  exact (eq_div_iff Catalan.one_add_I_zeta3_sq_ne_zero).mpr hmul

private lemma gies_choose_a_alphaY (q₀ : Gieseking.heisEt.Fiber Gieseking.yc) :
    ∃ a : ZMod 3,
      (Gieseking.heisToHom (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)) Gieseking.wB) ^ 3 =
        Gieseking.alphaY := by
  have hneg_z9sq_ne : (-Gieseking.zeta9 ^ 2 : ℂ) ≠ 0 := by
    intro h0
    have h3 := Gieseking.ptZeta6Val_pow_three
    rw [Gieseking.ptZeta6Val_eq_cube, h0] at h3
    norm_num at h3
  have hqu_pow : (Gieseking.heisToHom q₀ Gieseking.uB / (-Gieseking.zeta9 ^ 2)) ^ 3 = 1 := by
    have h1 : (Gieseking.heisToHom q₀ Gieseking.uB) ^ 3 = Gieseking.ptZeta6Val := by
      rw [← map_pow, Gieseking.uB_pow_three, Gieseking.heisToHom_commutes, poleUnit_val, map_sub,
        Gieseking.yc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero]
    have h2 : (-Gieseking.zeta9 ^ 2 : ℂ) ^ 3 = Gieseking.ptZeta6Val := Gieseking.ptZeta6Val_eq_cube.symm
    rw [div_pow, h1, h2, div_self]
    intro hz
    have h3 := Gieseking.ptZeta6Val_pow_three
    rw [hz] at h3
    norm_num at h3
  obtain ⟨r, hr⟩ := Gieseking.eq_zeta3_pow_zmod hqu_pow
  let a : ZMod 3 := -r
  refine ⟨a, ?_⟩
  let q₁ : Gieseking.heisEt.Fiber Gieseking.yc := Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)
  have hq₁_u : Gieseking.heisToHom q₁ Gieseking.uB = -Gieseking.zeta9 ^ 2 := by
    have ha' : Gieseking.X_aut ^ a.val = Gieseking.heisAut ⟨a, 0, 0⟩ := by
      change Gieseking.X_aut ^ a.val =
        Gieseking.Z_aut ^ (0 : ZMod 3).val * Gieseking.Y_aut ^ (0 : ZMod 3).val * Gieseking.X_aut ^ a.val
      simp [ZMod.val_zero]
    change Gieseking.heisToHom (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)) Gieseking.uB =
      -Gieseking.zeta9 ^ 2
    rw [ha', Gieseking.fiberCompAut_apply, Gieseking.heisAut_apply_uB, map_mul, map_pow]
    have hζ_q0 : Gieseking.heisToHom q₀ (algebraMap Gieseking.K0 Gieseking.HeisB Gieseking.zeta3K0) =
        Gieseking.zeta3 := by
      change Gieseking.heisToHom q₀
        (algebraMap Gieseking.line.R Gieseking.HeisB
          (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0)) = _
      rw [Gieseking.heisToHom_commutes, Sol.commutes]; rfl
    rw [hζ_q0, (div_eq_iff hneg_z9sq_ne).mp hr]
    calc Gieseking.zeta3 ^ a.val * (Gieseking.zeta3 ^ r.val * (-Gieseking.zeta9 ^ 2))
        = (Gieseking.zeta3 ^ a.val * Gieseking.zeta3 ^ r.val) * (-Gieseking.zeta9 ^ 2) := by ring
      _ = Gieseking.zeta3 ^ (a.val + r.val) * (-Gieseking.zeta9 ^ 2) := by rw [pow_add]
      _ = 1 * (-Gieseking.zeta9 ^ 2) := by
        have hdiv : 3 ∣ a.val + r.val := Nat.dvd_of_mod_eq_zero (by rw [← ZMod.val_add]; simp [a])
        obtain ⟨m, hm⟩ := hdiv
        rw [hm, pow_mul, Gieseking.zeta3_cubed, one_pow]
      _ = -Gieseking.zeta9 ^ 2 := one_mul _
  have hmul := congrArg (Gieseking.heisToHom q₁) Gieseking.wB_pow_three
  have hζ_q1 : Gieseking.heisToHom q₁ (algebraMap Gieseking.K0 Gieseking.HeisB Gieseking.zeta3K0) =
      Gieseking.zeta3 := by
    change Gieseking.heisToHom q₁
      (algebraMap Gieseking.line.R Gieseking.HeisB
        (algebraMap Gieseking.K0 Gieseking.line.R Gieseking.zeta3K0)) = _
    rw [Gieseking.heisToHom_commutes, Sol.commutes]; rfl
  simp only [map_mul, map_sub, map_one, map_pow, hζ_q1, hq₁_u] at hmul
  have hden_ne : 1 - Gieseking.zeta3 ^ 2 * (-Gieseking.zeta9 ^ 2) ≠ 0 := by
    have heq : 1 - Gieseking.zeta3 ^ 2 * (-Gieseking.zeta9 ^ 2) = 1 + Gieseking.zeta9 ^ 8 := by
      unfold Gieseking.zeta3; ring
    rw [heq]
    exact Gieseking.one_add_zeta9_pow_eight_ne_zero
  unfold Gieseking.alphaY
  exact (eq_div_iff hden_ne).mpr hmul

private lemma cat_heis_mat_eq (q₀ : Catalan.heisEt.Fiber Catalan.yc) :
    let φ : ProPath Catalan.yc Catalan.yc → Catalan.UT3 :=
      fun p => (Catalan.heisFiberEquiv q₀).symm (Catalan.heisEt.tr p q₀)
    let g₀ := Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc false)))
    let g₁ := Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc true)))
    let N : Bool → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun b => if b then g₁ - 1 else g₀ - 1
    ∃ (hN_nil : ∀ l : List Bool, 2 < l.length → (l.map N).prod = 0),
      (∀ p : ProPath Catalan.yc Catalan.yc,
        Catalan.ut3ToMat (φ p) = Series.eval N hN_nil (Catalan.bBasis.proBetti (ZMod 3) 2 p)) ∧
      ((g₀ - 1) * (g₁ - 1) - (g₁ - 1) * (g₀ - 1)) 0 2 = 1 := by
  intro φ g₀ g₁ N
  have hφ_refl : φ (.refl Catalan.yc) = 1 := by
    apply (Catalan.heisFiberEquiv q₀).injective
    have h1 := ((Catalan.heisFiberEquiv q₀).apply_symm_apply
      (Catalan.heisEt.tr (.refl Catalan.yc) q₀)).symm
    change Catalan.heisEt.tr (ProPath.refl Catalan.yc) q₀ =
      Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (ProPath.refl Catalan.yc))) at h1
    change Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (.refl Catalan.yc))) =
      Catalan.fiberCompAut q₀ (Catalan.heisAut 1)
    rw [← h1, Catalan.heisEt.tr_refl, map_one]
    exact (Catalan.fiberCompAut_one q₀).symm
  have hφ_trans (p q : ProPath Catalan.yc Catalan.yc) : φ (p.trans q) = φ q * φ p := by
    apply (Catalan.heisFiberEquiv q₀).injective
    have hφ_eq (r : ProPath Catalan.yc Catalan.yc) :
        Catalan.heisEt.tr r q₀ = Catalan.fiberCompAut q₀ (Catalan.heisAut (φ r)) :=
      ((Catalan.heisFiberEquiv q₀).apply_symm_apply _).symm
    have h1 := hφ_eq (p.trans q)
    have h2 : Catalan.heisEt.tr (p.trans q) q₀ =
        Catalan.heisEt.tr q (Catalan.heisEt.tr p q₀) := Catalan.heisEt.tr_trans p q q₀
    rw [h2, hφ_eq p, Catalan.tr_fiberCompAut, hφ_eq q, ← Catalan.fiberCompAut_mul, ← map_mul] at h1
    change Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (p.trans q))) =
      Catalan.fiberCompAut q₀ (Catalan.heisAut (φ q * φ p))
    exact h1.symm
  have hφ_cont : Continuous φ :=
    ((Catalan.heisEt.lc Catalan.yc Catalan.yc q₀).comp (Catalan.heisFiberEquiv q₀).symm).continuous
  have hN_tri (b : Bool) (i j : Fin 3) (hji : j ≤ i) : N b i j = 0 := by
    have hdiag (g : Catalan.UT3) (i j : Fin 3) (hji : j ≤ i) :
        (Catalan.ut3ToMat g - 1) i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hji ⊢ <;> simp [Catalan.ut3ToMat]
    cases b
    · exact hdiag _ i j hji
    · exact hdiag _ i j hji
  have hN_nil (l : List Bool) (hl : 2 < l.length) : (l.map N).prod = 0 := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l'⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      rw [Catalan.strictly_upper_tri_prod_three (hN_tri a) (hN_tri b) (hN_tri d), zero_mul]
  refine ⟨hN_nil, fun p => ?_, ?_⟩
  · induction p using ProPath.induction with
    | closed =>
      have h1 : Continuous (fun q : ProPath Catalan.yc Catalan.yc => Catalan.ut3ToMat (φ q)) :=
        continuous_of_discreteTopology.comp hφ_cont
      have h2 : Continuous (fun q : ProPath Catalan.yc Catalan.yc =>
          Series.eval N hN_nil (Catalan.bBasis.proBetti (ZMod 3) 2 q)) :=
        continuous_of_discreteTopology.comp Catalan.bBasis.continuous_proBetti
      exact isClosed_eq h1 h2
    | of γ =>
      let F1 : FundamentalGroup (Sol Catalan.ιK0 Catalan.line.R) Catalan.yc →*
          Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => Catalan.ut3ToMat (φ (.of g))
          map_one' := by rw [FundamentalGroup.one_def, ProPath.of_refl, hφ_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, hφ_trans, map_mul] }
      let F2 : FundamentalGroup (Sol Catalan.ιK0 Catalan.line.R) Catalan.yc →*
          Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => Series.eval N hN_nil (Catalan.bBasis.proBetti (ZMod 3) 2 (.of g))
          map_one' := by
            rw [FundamentalGroup.one_def, ProPath.of_refl, PathBasis.proBetti_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, PathBasis.proBetti_trans, map_mul] }
      have hgen (i : Bool) :
          F1 (Catalan.bBasis.gen Catalan.yc i) = F2 (Catalan.bBasis.gen Catalan.yc i) := by
        dsimp [F1, F2]
        rw [PathBasis.proBetti_of, PathBasis.betti_gen]
        simp only [map_add, map_one, Series.eval_X]
        cases i <;> simp [N, g₀, g₁]
      exact DFunLike.congr_fun (Catalan.bBasis.hom_ext hgen) γ
  · obtain ⟨ha0, hb0, ha1, hb1⟩ := cat_heis_gen_ab q₀
    have hcomm (u₀ u₁ : Catalan.UT3) :
        ((Catalan.ut3ToMat u₀ - 1) * (Catalan.ut3ToMat u₁ - 1) -
          (Catalan.ut3ToMat u₁ - 1) * (Catalan.ut3ToMat u₀ - 1)) 0 2 =
          u₀.a * u₁.b - u₁.a * u₀.b := by
      simp [Catalan.ut3ToMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      try ring
    have h1 := hcomm (φ (.of (Catalan.bBasis.gen Catalan.yc false)))
      (φ (.of (Catalan.bBasis.gen Catalan.yc true)))
    change ((g₀ - 1) * (g₁ - 1) - (g₁ - 1) * (g₀ - 1)) 0 2 = _ at h1
    rw [h1]
    change (φ (.of (Catalan.bBasis.gen Catalan.yc false))).a = 1 at ha0
    change (φ (.of (Catalan.bBasis.gen Catalan.yc false))).b = 0 at hb0
    change (φ (.of (Catalan.bBasis.gen Catalan.yc true))).a = 0 at ha1
    change (φ (.of (Catalan.bBasis.gen Catalan.yc true))).b = 1 at hb1
    rw [ha0, hb0, ha1, hb1]
    ring

private lemma gies_heis_mat_eq (q₀ : Gieseking.heisEt.Fiber Gieseking.yc) :
    let φ : ProPath Gieseking.yc Gieseking.yc → Gieseking.UT3 :=
      fun p => (Gieseking.heisFiberEquiv q₀).symm (Gieseking.heisEt.tr p q₀)
    let g₀ := Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc false)))
    let g₁ := Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc true)))
    let N : Bool → Matrix (Fin 3) (Fin 3) (ZMod 3) := fun b => if b then g₁ - 1 else g₀ - 1
    ∃ (hN_nil : ∀ l : List Bool, 2 < l.length → (l.map N).prod = 0),
      (∀ p : ProPath Gieseking.yc Gieseking.yc,
        Gieseking.ut3ToMat (φ p) = Series.eval N hN_nil (Gieseking.bBasis.proBetti (ZMod 3) 2 p)) ∧
      ((g₀ - 1) * (g₁ - 1) - (g₁ - 1) * (g₀ - 1)) 0 2 = 1 := by
  intro φ g₀ g₁ N
  have hφ_refl : φ (.refl Gieseking.yc) = 1 := by
    apply (Gieseking.heisFiberEquiv q₀).injective
    have h1 := ((Gieseking.heisFiberEquiv q₀).apply_symm_apply
      (Gieseking.heisEt.tr (.refl Gieseking.yc) q₀)).symm
    change Gieseking.heisEt.tr (ProPath.refl Gieseking.yc) q₀ =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (ProPath.refl Gieseking.yc))) at h1
    change Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (.refl Gieseking.yc))) =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut 1)
    rw [← h1, Gieseking.heisEt.tr_refl, map_one]
    exact (Gieseking.fiberCompAut_one q₀).symm
  have hφ_trans (p q : ProPath Gieseking.yc Gieseking.yc) : φ (p.trans q) = φ q * φ p := by
    apply (Gieseking.heisFiberEquiv q₀).injective
    have hφ_eq (r : ProPath Gieseking.yc Gieseking.yc) :
        Gieseking.heisEt.tr r q₀ = Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ r)) :=
      ((Gieseking.heisFiberEquiv q₀).apply_symm_apply _).symm
    have h1 := hφ_eq (p.trans q)
    have h2 : Gieseking.heisEt.tr (p.trans q) q₀ =
        Gieseking.heisEt.tr q (Gieseking.heisEt.tr p q₀) := Gieseking.heisEt.tr_trans p q q₀
    rw [h2, hφ_eq p, Gieseking.tr_fiberCompAut, hφ_eq q, ← Gieseking.fiberCompAut_mul, ← map_mul] at h1
    change Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (p.trans q))) =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ q * φ p))
    exact h1.symm
  have hφ_cont : Continuous φ :=
    ((Gieseking.heisEt.lc Gieseking.yc Gieseking.yc q₀).comp (Gieseking.heisFiberEquiv q₀).symm).continuous
  have hN_tri (b : Bool) (i j : Fin 3) (hji : j ≤ i) : N b i j = 0 := by
    have hdiag (g : Gieseking.UT3) (i j : Fin 3) (hji : j ≤ i) :
        (Gieseking.ut3ToMat g - 1) i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hji ⊢ <;> simp [Gieseking.ut3ToMat]
    cases b
    · exact hdiag _ i j hji
    · exact hdiag _ i j hji
  have hN_nil (l : List Bool) (hl : 2 < l.length) : (l.map N).prod = 0 := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, l'⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      rw [Gieseking.strictly_upper_tri_prod_three (hN_tri a) (hN_tri b) (hN_tri d), zero_mul]
  refine ⟨hN_nil, fun p => ?_, ?_⟩
  · induction p using ProPath.induction with
    | closed =>
      have h1 : Continuous (fun q : ProPath Gieseking.yc Gieseking.yc => Gieseking.ut3ToMat (φ q)) :=
        continuous_of_discreteTopology.comp hφ_cont
      have h2 : Continuous (fun q : ProPath Gieseking.yc Gieseking.yc =>
          Series.eval N hN_nil (Gieseking.bBasis.proBetti (ZMod 3) 2 q)) :=
        continuous_of_discreteTopology.comp Gieseking.bBasis.continuous_proBetti
      exact isClosed_eq h1 h2
    | of γ =>
      let F1 : FundamentalGroup (Sol Gieseking.ιK0 Gieseking.line.R) Gieseking.yc →*
          Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => Gieseking.ut3ToMat (φ (.of g))
          map_one' := by rw [FundamentalGroup.one_def, ProPath.of_refl, hφ_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, hφ_trans, map_mul] }
      let F2 : FundamentalGroup (Sol Gieseking.ιK0 Gieseking.line.R) Gieseking.yc →*
          Matrix (Fin 3) (Fin 3) (ZMod 3) :=
        { toFun := fun g => Series.eval N hN_nil (Gieseking.bBasis.proBetti (ZMod 3) 2 (.of g))
          map_one' := by
            rw [FundamentalGroup.one_def, ProPath.of_refl, PathBasis.proBetti_refl, map_one]
          map_mul' := fun g₁ g₂ => by
            rw [FundamentalGroup.mul_def, ProPath.of_trans, PathBasis.proBetti_trans, map_mul] }
      have hgen (i : Bool) :
          F1 (Gieseking.bBasis.gen Gieseking.yc i) = F2 (Gieseking.bBasis.gen Gieseking.yc i) := by
        dsimp [F1, F2]
        rw [PathBasis.proBetti_of, PathBasis.betti_gen]
        simp only [map_add, map_one, Series.eval_X]
        cases i <;> simp [N, g₀, g₁]
      exact DFunLike.congr_fun (Gieseking.bBasis.hom_ext hgen) γ
  · obtain ⟨ha0, hb0, ha1, hb1⟩ := gies_heis_gen_ab q₀
    have hcomm (u₀ u₁ : Gieseking.UT3) :
        ((Gieseking.ut3ToMat u₀ - 1) * (Gieseking.ut3ToMat u₁ - 1) -
          (Gieseking.ut3ToMat u₁ - 1) * (Gieseking.ut3ToMat u₀ - 1)) 0 2 =
          u₀.a * u₁.b - u₁.a * u₀.b := by
      simp [Gieseking.ut3ToMat, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      try ring
    have h1 := hcomm (φ (.of (Gieseking.bBasis.gen Gieseking.yc false)))
      (φ (.of (Gieseking.bBasis.gen Gieseking.yc true)))
    change ((g₀ - 1) * (g₁ - 1) - (g₁ - 1) * (g₀ - 1)) 0 2 = _ at h1
    rw [h1]
    change (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))).a = 1 at ha0
    change (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))).b = 0 at hb0
    change (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))).a = 0 at ha1
    change (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))).b = 1 at hb1
    rw [ha0, hb0, ha1, hb1]
    ring

private lemma twords2_C_comm_zmod3_eq :
    (Series.W [false, true] - Series.W [true, false] : TWords (ZMod 3) Bool 2) =
      Series.X false * Series.X true - Series.X true * Series.X false := by
  have hprod (x y : Bool) :
      (Series.W [x, y] : TWords (ZMod 3) Bool 2) = Series.X x * Series.X y := by
    ext l hl
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · simp [Series.W_apply, Series.X_apply]
    · simp [Catalan.twords2_mul_word1, Series.W_apply, Series.X_apply]
    · cases a <;> cases b <;> cases x <;> cases y <;>
        simp [Catalan.twords2_mul_word2, Series.W_apply, Series.X_apply]
    · simp at hl
  rw [hprod false true, hprod true false]

theorem c_Cat_σ₁_mod3 : PadicInt.toZMod (c_Cat σ₁Cat) = 0 := by
  obtain ⟨p₀, hp₀_fix⟩ := build_Cat_p0_fix σ₁ σ₁_Cat_K0 σ₁_mu σ₁_two
  let q₀ : Catalan.heisEt.Fiber Catalan.yc := Catalan.heisEt.tr (.of Catalan.gammaPath) p₀
  have hrel : ProPath.GalRel σ₁ (.of Catalan.gammaPath)
      (ProPath.galK Catalan.xPt Catalan.yPt σ₁Cat (.of Catalan.gammaPath)) :=
    ProPath.galK_rel Catalan.xPt Catalan.yPt σ₁Cat (.of Catalan.gammaPath) rfl
  have hconj := hrel.tr_conj Catalan.heisEt p₀
  rw [hp₀_fix] at hconj
  have htrδ : Catalan.heisEt.tr (δ_Cat σ₁Cat) q₀ = Sol.conj σ₁ (sigma_Cat_yc σ₁ σ₁_Cat_K0) q₀ := by
    dsimp [δ_Cat, q₀]
    rw [Catalan.heisEt.tr_trans, Catalan.heisEt.tr_symm, Equiv.symm_apply_apply, hconj]
  obtain ⟨a, ha⟩ := cat_choose_a_alphaI q₀
  have hq₁_w : σ₁ (Catalan.heisToHom (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)) Catalan.wB) =
      Catalan.heisToHom (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)) Catalan.wB :=
    σ₁_alphaI _ ha
  have hq₀_w : σ₁ (Catalan.heisToHom q₀ Catalan.wB) = Catalan.heisToHom q₀ Catalan.wB := by
    have hstep := cat_X_aut_step σ₁ σ₁_Cat_K0 σ₁_mu σ₁_1mI
      (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val)) hq₁_w (-a).val
    have hback : Catalan.fiberCompAut (Catalan.fiberCompAut q₀ (Catalan.X_aut ^ a.val))
        (Catalan.X_aut ^ (-a).val) = q₀ := by
      rw [← Catalan.fiberCompAut_mul, ← Catalan.X_aut_pow_add, add_neg_cancel, ZMod.val_zero,
        pow_zero, Catalan.fiberCompAut_one]
    rwa [hback] at hstep
  have hq₀_u : σ₁ (Catalan.heisToHom q₀ Catalan.uB) = Catalan.heisToHom q₀ Catalan.uB := by
    have h1 : (Catalan.heisToHom q₀ Catalan.uB) ^ 3 = I := by
      rw [← map_pow, Catalan.uB_pow_three, Catalan.heisToHom_commutes, poleUnit_val, map_sub,
        Catalan.yc_t, Sol.commutes, Catalan.poles_false, map_zero, sub_zero]
    exact sigma_I_pow_root σ₁ σ₁_Cat_K0 σ₁_mu 1 h1
  have hq₀_v : σ₁ (Catalan.heisToHom q₀ Catalan.vB) = Catalan.heisToHom q₀ Catalan.vB := by
    have h1 : (Catalan.heisToHom q₀ Catalan.vB) ^ 3 = 1 - I := by
      rw [← map_pow, Catalan.vB_pow_three, Catalan.heisToHom_commutes, map_neg, poleUnit_val,
        map_sub, Catalan.yc_t, Sol.commutes, Catalan.poles_true, map_one]
      ring
    exact σ₁_1mI 1 _ h1
  have hconj_id : Sol.conj σ₁ (sigma_Cat_yc σ₁ σ₁_Cat_K0) q₀ = q₀ :=
    Catalan.sol_heis_algHom_ext hq₀_u hq₀_v hq₀_w
  have htr_id : Catalan.heisEt.tr (δ_Cat σ₁Cat) q₀ = q₀ := htrδ.trans hconj_id
  let φ : ProPath Catalan.yc Catalan.yc → Catalan.UT3 :=
    fun p => (Catalan.heisFiberEquiv q₀).symm (Catalan.heisEt.tr p q₀)
  have hφ_1 : φ (δ_Cat σ₁Cat) = 1 := by
    apply (Catalan.heisFiberEquiv q₀).injective
    have h1 := ((Catalan.heisFiberEquiv q₀).apply_symm_apply (Catalan.heisEt.tr (δ_Cat σ₁Cat) q₀)).symm
    change Catalan.heisEt.tr (δ_Cat σ₁Cat) q₀ =
      Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (δ_Cat σ₁Cat))) at h1
    change Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (δ_Cat σ₁Cat))) =
      Catalan.fiberCompAut q₀ (Catalan.heisAut 1)
    rw [← h1, htr_id, map_one, Catalan.fiberCompAut_one]
  obtain ⟨hN_nil, hmat_eq, hcomm02⟩ := cat_heis_mat_eq q₀
  have hδ_mat := hmat_eq (δ_Cat σ₁Cat)
  change Catalan.ut3ToMat (φ (δ_Cat σ₁Cat)) = _ at hδ_mat
  rw [hφ_1, map_one] at hδ_mat
  have hmod : Catalan.bBasis.proBetti (ZMod 3) 2 (δ_Cat σ₁Cat) =
      1 + PadicInt.toZMod (c_Cat σ₁Cat) • (Series.W [false, true] - Series.W [true, false]) := by
    have h2 := Catalan.bBasis.map_proBetti (n := 2) (ZHat.continuous_mod 3) (δ_Cat σ₁Cat)
    have h3 : Series.map PadicInt.toZMod (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat σ₁Cat)) =
        Catalan.bBasis.proBetti (ZMod 3) 2 (δ_Cat σ₁Cat) := by
      rw [← h2, ← Catalan.bBasis.map_proBetti (n := 2) (ZHat.continuous_proj Catalan.p3)]
      ext l hl
      simp only [Series.map_apply]
      exact (ZHat.mod_prime Catalan.p3 _).symm
    rw [← h3, proBetti_δ_Cat catWeight1Fix_σ₁]
    refine series_map_toZMod_one_add_smul_eq _ Catalan.C_comm _ ?_
    ext l hl
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩
    · simp [Catalan.C_comm]
    · simp [Catalan.C_comm]
    · cases x <;> cases y <;> simp [Catalan.C_comm]
    · simp at hl
  rw [hmod, twords2_C_comm_zmod3_eq, map_add, map_one, map_smul, map_sub, map_mul, map_mul,
    Series.eval_X, Series.eval_X] at hδ_mat
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 3) => M 0 2) hδ_mat.symm
  simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_add,
    Matrix.smul_apply, smul_eq_mul] at h02
  change PadicInt.toZMod (c_Cat σ₁Cat) *
    (((Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc false))) - 1) *
      (Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc true))) - 1) -
      (Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc true))) - 1) *
      (Catalan.ut3ToMat (φ (.of (Catalan.bBasis.gen Catalan.yc false))) - 1)) 0 2) = 0 at h02
  rw [hcomm02, mul_one] at h02
  exact h02

theorem c_Gies_σ₂_mod3 : PadicInt.toZMod (c_Gies σ₂GK) = 0 := by
  obtain ⟨p₀, hp₀_fix⟩ := build_Gies_p0_fix σ₂ σ₂_Gies_K0 σ₂_two
  let q₀ : Gieseking.heisEt.Fiber Gieseking.yc := Gieseking.heisEt.tr (.of Gieseking.gammaPath) p₀
  have hrel : ProPath.GalRel σ₂ (.of Gieseking.gammaPath)
      (ProPath.galK Gieseking.xPt Gieseking.yPt σ₂GK (.of Gieseking.gammaPath)) :=
    ProPath.galK_rel Gieseking.xPt Gieseking.yPt σ₂GK (.of Gieseking.gammaPath) rfl
  have hconj := hrel.tr_conj Gieseking.heisEt p₀
  rw [hp₀_fix] at hconj
  have htrδ : Gieseking.heisEt.tr (δ_Gies σ₂GK) q₀ =
      Sol.conj σ₂ (sigma_Gies_yc σ₂ σ₂_Gies_K0) q₀ := by
    dsimp [δ_Gies, q₀]
    rw [Gieseking.heisEt.tr_trans, Gieseking.heisEt.tr_symm, Equiv.symm_apply_apply, hconj]
  obtain ⟨a, ha⟩ := gies_choose_a_alphaY q₀
  have hq₁_w : σ₂ (Gieseking.heisToHom (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)) Gieseking.wB) =
      Gieseking.heisToHom (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)) Gieseking.wB :=
    σ₂_alphaY _ ha
  have hq₀_w : σ₂ (Gieseking.heisToHom q₀ Gieseking.wB) = Gieseking.heisToHom q₀ Gieseking.wB := by
    have hstep := gies_X_aut_step σ₂ σ₂_Gies_K0 σ₂_mu
      (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val)) hq₁_w (-a).val
    have hback : Gieseking.fiberCompAut (Gieseking.fiberCompAut q₀ (Gieseking.X_aut ^ a.val))
        (Gieseking.X_aut ^ (-a).val) = q₀ := by
      rw [← Gieseking.fiberCompAut_mul, ← Gieseking.X_aut_pow_add, add_neg_cancel, ZMod.val_zero,
        pow_zero, Gieseking.fiberCompAut_one]
    rwa [hback] at hstep
  have hq₀_u : σ₂ (Gieseking.heisToHom q₀ Gieseking.uB) = Gieseking.heisToHom q₀ Gieseking.uB := by
    have h1 : (Gieseking.heisToHom q₀ Gieseking.uB) ^ 3 = Gieseking.ptZeta6Val := by
      rw [← map_pow, Gieseking.uB_pow_three, Gieseking.heisToHom_commutes, poleUnit_val, map_sub,
        Gieseking.yc_t, Sol.commutes, Gieseking.poles_false, map_zero, sub_zero]
    exact sigma_ptZeta6_pow_root σ₂ σ₂_mu 1 h1
  have hq₀_v : σ₂ (Gieseking.heisToHom q₀ Gieseking.vB) = Gieseking.heisToHom q₀ Gieseking.vB := by
    have h1 : (Gieseking.heisToHom q₀ Gieseking.vB) ^ 3 = 1 - Gieseking.ptZeta6Val := by
      rw [← map_pow, Gieseking.vB_pow_three, Gieseking.heisToHom_commutes, map_neg, poleUnit_val,
        map_sub, Gieseking.yc_t, Sol.commutes, Gieseking.poles_true, map_one]
      ring
    exact sigma_one_sub_ptZeta6_pow_root σ₂ σ₂_mu 1 h1
  have hconj_id : Sol.conj σ₂ (sigma_Gies_yc σ₂ σ₂_Gies_K0) q₀ = q₀ :=
    Gieseking.sol_heis_algHom_ext hq₀_u hq₀_v hq₀_w
  have htr_id : Gieseking.heisEt.tr (δ_Gies σ₂GK) q₀ = q₀ := htrδ.trans hconj_id
  let φ : ProPath Gieseking.yc Gieseking.yc → Gieseking.UT3 :=
    fun p => (Gieseking.heisFiberEquiv q₀).symm (Gieseking.heisEt.tr p q₀)
  have hφ_1 : φ (δ_Gies σ₂GK) = 1 := by
    apply (Gieseking.heisFiberEquiv q₀).injective
    have h1 := ((Gieseking.heisFiberEquiv q₀).apply_symm_apply (Gieseking.heisEt.tr (δ_Gies σ₂GK) q₀)).symm
    change Gieseking.heisEt.tr (δ_Gies σ₂GK) q₀ =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (δ_Gies σ₂GK))) at h1
    change Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (δ_Gies σ₂GK))) =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut 1)
    rw [← h1, htr_id, map_one, Gieseking.fiberCompAut_one]
  obtain ⟨hN_nil, hmat_eq, hcomm02⟩ := gies_heis_mat_eq q₀
  have hδ_mat := hmat_eq (δ_Gies σ₂GK)
  change Gieseking.ut3ToMat (φ (δ_Gies σ₂GK)) = _ at hδ_mat
  rw [hφ_1, map_one] at hδ_mat
  have hmod : Gieseking.bBasis.proBetti (ZMod 3) 2 (δ_Gies σ₂GK) =
      1 + PadicInt.toZMod (c_Gies σ₂GK) • (Series.W [false, true] - Series.W [true, false]) := by
    have h2 := Gieseking.bBasis.map_proBetti (n := 2) (ZHat.continuous_mod 3) (δ_Gies σ₂GK)
    have h3 : Series.map PadicInt.toZMod (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies σ₂GK)) =
        Gieseking.bBasis.proBetti (ZMod 3) 2 (δ_Gies σ₂GK) := by
      rw [← h2, ← Gieseking.bBasis.map_proBetti (n := 2) (ZHat.continuous_proj Gieseking.p3)]
      ext l hl
      simp only [Series.map_apply]
      exact (ZHat.mod_prime Gieseking.p3 _).symm
    rw [← h3, proBetti_δ_Gies giesWeight1Fix_σ₂]
    refine series_map_toZMod_one_add_smul_eq _ Gieseking.C_comm _ ?_
    ext l hl
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩
    · simp [Gieseking.C_comm]
    · simp [Gieseking.C_comm]
    · cases x <;> cases y <;> simp [Gieseking.C_comm]
    · simp at hl
  rw [hmod, twords2_C_comm_zmod3_eq, map_add, map_one, map_smul, map_sub, map_mul, map_mul,
    Series.eval_X, Series.eval_X] at hδ_mat
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 3) => M 0 2) hδ_mat.symm
  simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2), zero_add,
    Matrix.smul_apply, smul_eq_mul] at h02
  change PadicInt.toZMod (c_Gies σ₂GK) *
    (((Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))) - 1) *
      (Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))) - 1) -
      (Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc true))) - 1) *
      (Gieseking.ut3ToMat (φ (.of (Gieseking.bBasis.gen Gieseking.yc false))) - 1)) 0 2) = 0 at h02
  rw [hcomm02, mul_one] at h02
  exact h02

theorem c_Cat_σ₂_mod3 : PadicInt.toZMod (c_Cat σ₂Cat) ≠ 0 := by
  obtain ⟨p₀, hp₀_fix⟩ := build_Cat_p0_fix σ₂ σ₂_Cat_K0 σ₂_mu σ₂_two
  let q₀ : Catalan.heisEt.Fiber Catalan.yc := Catalan.heisEt.tr (.of Catalan.gammaPath) p₀
  have hrel : ProPath.GalRel σ₂ (.of Catalan.gammaPath)
      (ProPath.galK Catalan.xPt Catalan.yPt σ₂Cat (.of Catalan.gammaPath)) :=
    ProPath.galK_rel Catalan.xPt Catalan.yPt σ₂Cat (.of Catalan.gammaPath) rfl
  have hconj := hrel.tr_conj Catalan.heisEt p₀
  rw [hp₀_fix] at hconj
  have htrδ : Catalan.heisEt.tr (δ_Cat σ₂Cat) q₀ = Sol.conj σ₂ (sigma_Cat_yc σ₂ σ₂_Cat_K0) q₀ := by
    dsimp [δ_Cat, q₀]
    rw [Catalan.heisEt.tr_trans, Catalan.heisEt.tr_symm, Equiv.symm_apply_apply, hconj]
  have hq₀_move : σ₂ (Catalan.heisToHom q₀ Catalan.wB) ≠ Catalan.heisToHom q₀ Catalan.wB := by
    intro hfix
    obtain ⟨a, ha⟩ := cat_choose_a_alphaI q₀
    have hstep := cat_X_aut_step σ₂ σ₂_Cat_K0 σ₂_mu σ₂_1mI q₀ hfix a.val
    exact σ₂_alphaI _ ha hstep
  have htr_ne : Catalan.heisEt.tr (δ_Cat σ₂Cat) q₀ ≠ q₀ := by
    intro h
    rw [htrδ] at h
    exact hq₀_move (DFunLike.congr_fun
      (congrArg (fun f : Catalan.heisEt.Fiber Catalan.yc => Catalan.heisToHom f) h) Catalan.wB)
  let φ : ProPath Catalan.yc Catalan.yc → Catalan.UT3 :=
    fun p => (Catalan.heisFiberEquiv q₀).symm (Catalan.heisEt.tr p q₀)
  have hφ_ne1 : φ (δ_Cat σ₂Cat) ≠ 1 := by
    intro h1
    apply htr_ne
    have hφ_eq := ((Catalan.heisFiberEquiv q₀).apply_symm_apply
      (Catalan.heisEt.tr (δ_Cat σ₂Cat) q₀)).symm
    change Catalan.heisEt.tr (δ_Cat σ₂Cat) q₀ =
      Catalan.fiberCompAut q₀ (Catalan.heisAut (φ (δ_Cat σ₂Cat))) at hφ_eq
    rw [hφ_eq, h1, map_one, Catalan.fiberCompAut_one]
  obtain ⟨_, hmat_eq, _⟩ := cat_heis_mat_eq q₀
  have hδ_mat := hmat_eq (δ_Cat σ₂Cat)
  intro hc
  have hmod : Catalan.bBasis.proBetti (ZMod 3) 2 (δ_Cat σ₂Cat) = 1 := by
    have h2 := Catalan.bBasis.map_proBetti (n := 2) (ZHat.continuous_mod 3) (δ_Cat σ₂Cat)
    have h3 : Series.map PadicInt.toZMod (Catalan.bBasis.proBetti ℤ_[3] 2 (δ_Cat σ₂Cat)) =
        Catalan.bBasis.proBetti (ZMod 3) 2 (δ_Cat σ₂Cat) := by
      rw [← h2, ← Catalan.bBasis.map_proBetti (n := 2) (ZHat.continuous_proj Catalan.p3)]
      ext l hl
      simp only [Series.map_apply]
      exact (ZHat.mod_prime Catalan.p3 _).symm
    rw [← h3, proBetti_δ_Cat catWeight1Fix_σ₂, map_add, map_one,
      series_map_toZMod_smul_zero _ hc, add_zero]
  rw [hmod, map_one] at hδ_mat
  exact hφ_ne1 (Catalan.ut3ToMat_injective (hδ_mat.trans (map_one Catalan.ut3ToMat).symm))

theorem c_Gies_σ₁_mod3 : PadicInt.toZMod (c_Gies σ₁GK) ≠ 0 := by
  obtain ⟨p₀, hp₀_fix⟩ := build_Gies_p0_fix σ₁ σ₁_Gies_K0 σ₁_two
  let q₀ : Gieseking.heisEt.Fiber Gieseking.yc := Gieseking.heisEt.tr (.of Gieseking.gammaPath) p₀
  have hrel : ProPath.GalRel σ₁ (.of Gieseking.gammaPath)
      (ProPath.galK Gieseking.xPt Gieseking.yPt σ₁GK (.of Gieseking.gammaPath)) :=
    ProPath.galK_rel Gieseking.xPt Gieseking.yPt σ₁GK (.of Gieseking.gammaPath) rfl
  have hconj := hrel.tr_conj Gieseking.heisEt p₀
  rw [hp₀_fix] at hconj
  have htrδ : Gieseking.heisEt.tr (δ_Gies σ₁GK) q₀ =
      Sol.conj σ₁ (sigma_Gies_yc σ₁ σ₁_Gies_K0) q₀ := by
    dsimp [δ_Gies, q₀]
    rw [Gieseking.heisEt.tr_trans, Gieseking.heisEt.tr_symm, Equiv.symm_apply_apply, hconj]
  have hq₀_move : σ₁ (Gieseking.heisToHom q₀ Gieseking.wB) ≠ Gieseking.heisToHom q₀ Gieseking.wB := by
    intro hfix
    obtain ⟨a, ha⟩ := gies_choose_a_alphaY q₀
    have hstep := gies_X_aut_step σ₁ σ₁_Gies_K0 σ₁_mu q₀ hfix a.val
    exact σ₁_alphaY _ ha hstep
  have htr_ne : Gieseking.heisEt.tr (δ_Gies σ₁GK) q₀ ≠ q₀ := by
    intro h
    rw [htrδ] at h
    exact hq₀_move (DFunLike.congr_fun
      (congrArg (fun f : Gieseking.heisEt.Fiber Gieseking.yc => Gieseking.heisToHom f) h)
      Gieseking.wB)
  let φ : ProPath Gieseking.yc Gieseking.yc → Gieseking.UT3 :=
    fun p => (Gieseking.heisFiberEquiv q₀).symm (Gieseking.heisEt.tr p q₀)
  have hφ_ne1 : φ (δ_Gies σ₁GK) ≠ 1 := by
    intro h1
    apply htr_ne
    have hφ_eq := ((Gieseking.heisFiberEquiv q₀).apply_symm_apply
      (Gieseking.heisEt.tr (δ_Gies σ₁GK) q₀)).symm
    change Gieseking.heisEt.tr (δ_Gies σ₁GK) q₀ =
      Gieseking.fiberCompAut q₀ (Gieseking.heisAut (φ (δ_Gies σ₁GK))) at hφ_eq
    rw [hφ_eq, h1, map_one, Gieseking.fiberCompAut_one]
  obtain ⟨_, hmat_eq, _⟩ := gies_heis_mat_eq q₀
  have hδ_mat := hmat_eq (δ_Gies σ₁GK)
  intro hc
  have hmod : Gieseking.bBasis.proBetti (ZMod 3) 2 (δ_Gies σ₁GK) = 1 := by
    have h2 := Gieseking.bBasis.map_proBetti (n := 2) (ZHat.continuous_mod 3) (δ_Gies σ₁GK)
    have h3 : Series.map PadicInt.toZMod (Gieseking.bBasis.proBetti ℤ_[3] 2 (δ_Gies σ₁GK)) =
        Gieseking.bBasis.proBetti (ZMod 3) 2 (δ_Gies σ₁GK) := by
      rw [← h2, ← Gieseking.bBasis.map_proBetti (n := 2) (ZHat.continuous_proj Gieseking.p3)]
      ext l hl
      simp only [Series.map_apply]
      exact (ZHat.mod_prime Gieseking.p3 _).symm
    rw [← h3, proBetti_δ_Gies giesWeight1Fix_σ₁, map_add, map_one,
      series_map_toZMod_smul_zero _ hc, add_zero]
  rw [hmod, map_one] at hδ_mat
  exact hφ_ne1 (Gieseking.ut3ToMat_injective (hδ_mat.trans (map_one Gieseking.ut3ToMat).symm))

/-! ## Nonvanishing of the 2×2 cocycle determinant -/

theorem det_cocycle_ne_zero :
    c_Cat σ₁Cat * c_Gies σ₂GK - c_Cat σ₂Cat * c_Gies σ₁GK ≠ 0 := by
  intro h
  have hm := congrArg PadicInt.toZMod h
  rw [map_sub, map_mul, map_mul, map_zero, c_Cat_σ₁_mod3, c_Gies_σ₂_mod3,
    zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hm
  rcases hm with h2 | h1
  · exact c_Cat_σ₂_mod3 h2
  · exact c_Gies_σ₁_mod3 h1

theorem det_e3_ne_zero :
    e3 (c_Cat σ₁Cat) * e3 (c_Gies σ₂GK) - e3 (c_Cat σ₂Cat) * e3 (c_Gies σ₁GK) ≠ 0 := by
  intro h
  have h0 : e3 (c_Cat σ₁Cat * c_Gies σ₂GK - c_Cat σ₂Cat * c_Gies σ₁GK) = e3 0 := by
    rw [map_sub, map_mul, map_mul, map_zero, h]
  exact det_cocycle_ne_zero (Arith.Local.stdEmbInt_injective 3 h0)

end OAI.NumberTheory.Transcendence.Joint
