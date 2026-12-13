module

public import OAI.NumberTheory.Transcendence.Gieseking.Mod109
public import OAI.NumberTheory.Transcendence.Fields.TopAuto
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Gieseking

open Complex IntermediateField Polynomial

/-! ## Elementary cyclic cubic Kummer descent -/

private lemma mem_adjoin_simple_of_mem {K : IntermediateField ℚ ℂ} {a x : ℂ} (hx : x ∈ K) :
    x ∈ K⟮a⟯ :=
  IntermediateField.algebraMap_mem K⟮a⟯ ⟨x, hx⟩

private lemma irreducible_of_deg_le_three {F : Type*} [Field F] {p : F[X]}
    (hpos : 1 ≤ p.natDegree) (hle : p.natDegree ≤ 3) (hno : ∀ x : F, ¬p.IsRoot x) :
    Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hpos; omega
  refine ⟨fun h => ?_, fun {q r} hpqr => ?_⟩
  · obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp h
    simp at hpos
  · have hq0 : q ≠ 0 := fun h => by rw [h, zero_mul] at hpqr; exact hp0 hpqr
    have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hpqr; exact hp0 hpqr
    have hdeg : q.natDegree + r.natDegree = p.natDegree := by rw [hpqr, natDegree_mul hq0 hr0]
    by_cases hqd : q.natDegree = 0
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
      exact isUnit_C.mpr (Ne.isUnit fun hc => hq0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, hc, map_zero]))
    · by_cases hrd : r.natDegree = 0
      · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hrd]
        exact isUnit_C.mpr (Ne.isUnit fun hc => hr0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hrd, hc, map_zero]))
      · exfalso
        have hlin : ∀ f : F[X], f.natDegree = 1 → ∃ x : F, f.IsRoot x := by
          intro f hf1
          have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf1; omega
          have hlc : f.coeff 1 ≠ 0 := by
            have := Polynomial.leadingCoeff_ne_zero.mpr hf0
            rwa [Polynomial.leadingCoeff, hf1] at this
          have hlin_eq : f = C (f.coeff 1) * X + C (f.coeff 0) := by
            ext n
            rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
            rcases n with _ | _ | k
            · simp
            · simp
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
          refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
          rw [IsRoot.def]
          calc eval (-f.coeff 0 / f.coeff 1) f
              = eval (-f.coeff 0 / f.coeff 1) (C (f.coeff 1) * X + C (f.coeff 0)) :=
                congrArg (eval _) hlin_eq
            _ = 0 := by simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp [hlc]; ring
        have h1 : q.natDegree = 1 ∨ r.natDegree = 1 := by omega
        rcases h1 with hq1 | hr1
        · obtain ⟨x, hx⟩ := hlin q hq1
          exact hno x (by rw [IsRoot.def, hpqr, eval_mul, hx, zero_mul])
        · obtain ⟨x, hx⟩ := hlin r hr1
          exact hno x (by rw [IsRoot.def, hpqr, eval_mul, hx, mul_zero])

theorem irreducible_X_pow_three_sub {F : Type*} [Field F] {a : F}
    (hno : ∀ c : F, c ^ 3 ≠ a) : Irreducible (X ^ 3 - C a : F[X]) := by
  have hdeg : (X ^ 3 - C a : F[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_deg_le_three (by rw [hdeg]; decide) (by rw [hdeg]) ?_
  intro c hc
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hc
  exact hno c hc

theorem eq_zeta3_pow_of_pow_three_eq {x y : ℂ} (h : x ^ 3 = y ^ 3) :
    ∃ r : Fin 3, x = zeta3 ^ (r : ℕ) * y := by
  have hfac : (x - y) * (x - zeta3 * y) * (x - zeta3 ^ 2 * y) = 0 := by
    have hz1 : 1 + zeta3 + zeta3 ^ 2 = 0 := by linear_combination zeta3_sq_add
    have hz2 : zeta3 + zeta3 ^ 2 + zeta3 ^ 3 = 0 := by
      rw [zeta3_cubed]; linear_combination zeta3_sq_add
    calc (x - y) * (x - zeta3 * y) * (x - zeta3 ^ 2 * y)
        = x ^ 3 - y ^ 3 * zeta3 ^ 3
          - x ^ 2 * y * (1 + zeta3 + zeta3 ^ 2)
          + x * y ^ 2 * (zeta3 + zeta3 ^ 2 + zeta3 ^ 3) := by ring
      _ = 0 := by
        rw [h, zeta3_cubed, hz1]
        linear_combination (x * y ^ 2) * zeta3_sq_add
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
    · exact ⟨1, by simp [sub_eq_zero.mp h2]⟩
  · exact ⟨2, by simp [sub_eq_zero.mp h3]⟩

theorem zeta3_pow_ne_of_ne {r s : ℕ} (hr : r < 3) (hs : s < 3) (hne : r ≠ s) :
    zeta3 ^ r ≠ zeta3 ^ s := by
  intro hcz
  rcases Nat.lt_trichotomy r s with hlt | heq | hgt
  · have hd : zeta3 ^ (s - r) = 1 → False := by
      intro h1
      have hsr : s - r = 1 ∨ s - r = 2 := by omega
      rcases hsr with hsr1 | hsr2
      · rw [hsr1, pow_one] at h1; exact zeta3_ne_one h1
      · rw [hsr2] at h1
        have hzq := zeta3_sq_add
        have hsum : zeta3 = -2 := by linear_combination hzq - h1
        rw [hsum] at h1; norm_num at h1
    have hk : zeta3 ^ r * (zeta3 ^ (s - r) - 1) = 0 := by
      rw [mul_sub, ← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hcz, sub_self]
    rcases mul_eq_zero.mp hk with hr0 | hsr0
    · have hp : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · simp at hr0
      · simp at hr0; have h3 := zeta3_cubed; rw [hr0] at h3; norm_num at h3
      · have h3 := zeta3_cubed; rw [show zeta3 ^ 3 = zeta3 ^ 2 * zeta3 by ring, hr0] at h3; norm_num at h3
    · exact hd (sub_eq_zero.mp hsr0)
  · exact hne heq
  · have hd : zeta3 ^ (r - s) = 1 → False := by
      intro h1
      have hrs : r - s = 1 ∨ r - s = 2 := by omega
      rcases hrs with hrs1 | hrs2
      · rw [hrs1, pow_one] at h1; exact zeta3_ne_one h1
      · rw [hrs2] at h1
        have hzq := zeta3_sq_add
        have hsum : zeta3 = -2 := by linear_combination hzq - h1
        rw [hsum] at h1; norm_num at h1
    have hk : zeta3 ^ s * (zeta3 ^ (r - s) - 1) = 0 := by
      rw [mul_sub, ← pow_add, Nat.add_sub_of_le hgt.le, mul_one, hcz, sub_self]
    rcases mul_eq_zero.mp hk with hs0 | hrs0
    · have hp : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · simp at hs0
      · simp at hs0; have h3 := zeta3_cubed; rw [hs0] at h3; norm_num at h3
      · have h3 := zeta3_cubed; rw [show zeta3 ^ 3 = zeta3 ^ 2 * zeta3 by ring, hs0] at h3; norm_num at h3
    · exact hd (sub_eq_zero.mp hrs0)

private lemma cubic_step_aux (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a) :
    ∃ τ : F⟮α⟯ →ₐ[F] F⟮α⟯,
      (τ ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : ℂ) = zeta3 * α ∧
      (∀ z : F⟮α⟯, τ (τ (τ z)) = z) ∧
      (∀ z : F⟮α⟯, τ z = z → (z : ℂ) ∈ F) ∧
      (∀ {b : ℂ} (hbF : b ∈ F) {y : ℂ} (hyF : y ∈ F⟮α⟯), y ^ 3 = b →
        ∃ r : Fin 3, ∃ c ∈ F, b = c ^ 3 * a ^ (r : ℕ)) := by
  have hα_int : IsIntegral F α := by
    refine ⟨X ^ 3 - C ⟨a, haF⟩, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hα]
  let fpoly : F[X] := X ^ 3 - C ⟨a, haF⟩
  have hf_irr : Irreducible fpoly := irreducible_X_pow_three_sub (fun ⟨c, hc⟩ he =>
    hno c hc (congrArg Subtype.val he))
  have hf_mon : fpoly.Monic := monic_X_pow_sub_C _ (by decide)
  have hf_aeval : aeval α fpoly = 0 := by simp [fpoly, hα]
  have hmin : minpoly F α = fpoly := (minpoly.eq_of_irreducible_of_monic hf_irr hf_aeval hf_mon).symm
  let pb := IntermediateField.adjoin.powerBasis hα_int
  have hdim : pb.dim = 3 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    dsimp [fpoly]; compute_degree!
  let ζF : F⟮α⟯ := algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩
  have hα_mem : α ∈ F⟮α⟯ := IntermediateField.mem_adjoin_simple_self F α
  have hζα_aeval : aeval (ζF * pb.gen) (minpoly F (pb.gen : F⟮α⟯)) = 0 := by
    have hmin_pb : minpoly F (pb.gen : F⟮α⟯) = fpoly := by
      refine (minpoly.eq_of_irreducible_of_monic hf_irr (Subtype.ext ?_) hf_mon).symm
      simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C, Subalgebra.coe_zero]
      change (pb.gen : ℂ) ^ 3 - a = 0
      rw [show (pb.gen : ℂ) = α from rfl, hα, sub_self]
    rw [hmin_pb]
    apply Subtype.ext
    simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C]
    change (zeta3 * α) ^ 3 - a = 0
    rw [mul_pow, zeta3_cubed, one_mul, hα, sub_self]
  let τ : F⟮α⟯ →ₐ[F] F⟮α⟯ := pb.lift (ζF * pb.gen) hζα_aeval
  have hτ_gen : τ pb.gen = ζF * pb.gen := pb.lift_gen _ _
  have hτ_cube : ∀ z : F⟮α⟯, τ (τ (τ z)) = z := by
    have heq : τ.comp (τ.comp τ) = AlgHom.id F F⟮α⟯ := by
      apply pb.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
      rw [hτ_gen, map_mul, hτ_gen, AlgHom.commutes, map_mul, map_mul, hτ_gen, AlgHom.commutes]
      ext
      change zeta3 * (zeta3 * (zeta3 * α)) = α
      linear_combination α * zeta3_cubed
    exact fun z => DFunLike.congr_fun heq z
  have hcoord_eq {y : F⟮α⟯} {r : Fin 3} (hr : (τ y : ℂ) = zeta3 ^ (r : ℕ) * (y : ℂ)) :
      ∀ i : Fin pb.dim, (i : ℕ) ≠ (r : ℕ) → pb.basis.repr y i = 0 := by
    let coords := pb.basis.repr y
    have hy_expand : y = ∑ i : Fin pb.dim, (coords i) • (pb.gen ^ (i : ℕ)) := by
      simpa [pb.basis_eq_pow] using (pb.basis.sum_repr y).symm
    have hτ_expand : τ y = ∑ i : Fin pb.dim, (coords i) • (ζF ^ (i : ℕ) * pb.gen ^ (i : ℕ)) := by
      calc τ y = τ (∑ i : Fin pb.dim, (coords i) • (pb.gen ^ (i : ℕ))) := congrArg τ hy_expand
        _ = ∑ i : Fin pb.dim, (coords i) • ((τ pb.gen) ^ (i : ℕ)) := by
            simp [map_sum, Algebra.smul_def, map_mul, map_pow]
        _ = ∑ i : Fin pb.dim, (coords i) • (ζF ^ (i : ℕ) * pb.gen ^ (i : ℕ)) := by
            simp [hτ_gen, mul_pow]
    have hdiff_zero : ∑ i : Fin pb.dim, ((⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ)) * coords i) • pb.basis i = 0 := by
      have hmul : algebraMap F F⟮α⟯ (⟨zeta3, hζ⟩ ^ (r : ℕ)) * y = τ y := by
        ext; simpa using hr.symm
      have hlhs : algebraMap F F⟮α⟯ (⟨zeta3, hζ⟩ ^ (r : ℕ)) * y =
          ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (r : ℕ) * coords i) • pb.basis i := by
        rw [hy_expand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pb.basis_eq_pow, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have hrhs : τ y = ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (i : ℕ) * coords i) • pb.basis i := by
        rw [hτ_expand]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pb.basis_eq_pow, Algebra.smul_def, Algebra.smul_def, map_mul]
        change _ = algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩ ^ (i : ℕ) * _ * _
        simp only [ζF]; ring
      have h0 : ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (r : ℕ) * coords i) • pb.basis i -
          ∑ i : Fin pb.dim, (⟨zeta3, hζ⟩ ^ (i : ℕ) * coords i) • pb.basis i = 0 := by
        rw [← hlhs, ← hrhs, hmul, sub_self]
      simpa [Finset.sum_sub_distrib, sub_smul, sub_mul] using h0
    have hlin := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ hdiff_zero
    intro i hi
    have hci : ((⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ)) * coords i) = 0 := hlin i
    have hne : (⟨zeta3, hζ⟩ ^ (r : ℕ) - ⟨zeta3, hζ⟩ ^ (i : ℕ) : F) ≠ 0 := by
      intro hz
      have hcz : zeta3 ^ (r : ℕ) = zeta3 ^ (i : ℕ) := by
        have := congrArg Subtype.val hz
        simpa [sub_eq_zero] using this
      exact zeta3_pow_ne_of_ne r.2 (by omega) (Ne.symm hi) hcz
    exact (mul_eq_zero.mp hci).resolve_left hne
  have hfixed : ∀ z : F⟮α⟯, τ z = z → (z : ℂ) ∈ F := by
    intro z hz
    have hzr : (τ z : ℂ) = zeta3 ^ ((0 : Fin 3) : ℕ) * (z : ℂ) := by simp [hz]
    have hcz := hcoord_eq hzr
    let r0 : Fin pb.dim := ⟨0, by omega⟩
    have hr0 : pb.basis r0 = 1 := by rw [pb.basis_eq_pow]; simp [r0]
    have hz_expand : z = (pb.basis.repr z r0) • (1 : F⟮α⟯) := by
      have hs := (pb.basis.sum_repr z).symm
      conv_lhs => rw [hs]
      rw [Finset.sum_eq_single r0]
      · rw [hr0]
      · intro i _ hne
        have hine : (i : ℕ) ≠ ((0 : Fin 3) : ℕ) := fun h => hne (Fin.ext h)
        simp [hcz i hine]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hcoe : (z : ℂ) = (pb.basis.repr z r0 : ℂ) := by
      have := congrArg Subtype.val hz_expand
      simpa [Algebra.smul_def] using this
    rw [hcoe]
    exact (pb.basis.repr z r0).2
  refine ⟨τ, ?_, hτ_cube, hfixed, ?_⟩
  · have : (pb.gen : F⟮α⟯) = ⟨α, hα_mem⟩ := rfl
    rw [← this, hτ_gen]; rfl
  · intro b hbF y hyF hy
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    have hτy_pow : (τ ysub : ℂ) ^ 3 = (ysub : ℂ) ^ 3 := by
      have h1 : (τ ysub) ^ 3 = τ (ysub ^ 3) := (map_pow τ ysub 3).symm
      have h2 : ysub ^ 3 = algebraMap F F⟮α⟯ ⟨b, hbF⟩ := Subtype.ext hy
      rw [← Subalgebra.coe_pow, ← map_pow, h2, AlgHom.commutes]
      simp [ysub, hy]
    obtain ⟨r, hr⟩ := eq_zeta3_pow_of_pow_three_eq hτy_pow
    have hcz := hcoord_eq hr
    let rdim : Fin pb.dim := ⟨r, by omega⟩
    have hrdim : pb.basis rdim = pb.gen ^ (r : ℕ) := by
      rw [pb.basis_eq_pow]
    have hy_expand : ysub = (pb.basis.repr ysub rdim) • (pb.gen ^ (r : ℕ)) := by
      have hs := (pb.basis.sum_repr ysub).symm
      conv_lhs => rw [hs]
      rw [Finset.sum_eq_single rdim]
      · rw [hrdim]
      · intro i _ hne
        have hine : (i : ℕ) ≠ (r : ℕ) := fun h => hne (Fin.ext h)
        simp [hcz i hine]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    refine ⟨r, (pb.basis.repr ysub rdim : ℂ), (pb.basis.repr ysub rdim).2, ?_⟩
    have hcoe : y = (pb.basis.repr ysub rdim : ℂ) * α ^ (r : ℕ) := by
      have := congrArg Subtype.val hy_expand
      change y = (pb.basis.repr ysub rdim : ℂ) * ((pb.gen : F⟮α⟯) : ℂ) ^ (r : ℕ) at this
      exact this
    calc b = y ^ 3 := hy.symm
      _ = ((pb.basis.repr ysub rdim : ℂ) * α ^ (r : ℕ)) ^ 3 := by rw [hcoe]
      _ = (pb.basis.repr ysub rdim : ℂ) ^ 3 * (α ^ 3) ^ (r : ℕ) := by ring
      _ = (pb.basis.repr ysub rdim : ℂ) ^ 3 * a ^ (r : ℕ) := by rw [hα]

theorem cube_descent_step (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a)
    {b : ℂ} (hbF : b ∈ F) {y : ℂ} (hyF : y ∈ F⟮α⟯) (hy : y ^ 3 = b) :
    ∃ r : Fin 3, ∃ c ∈ F, b = c ^ 3 * a ^ (r : ℕ) := by
  obtain ⟨_, _, _, _, hdesc⟩ := cubic_step_aux F hζ haF hno hα
  exact hdesc hbF hyF hy

theorem norm3_step (F : IntermediateField ℚ ℂ) (hζ : zeta3 ∈ F)
    {a : ℂ} (haF : a ∈ F) (hno : ∀ c ∈ F, c ^ 3 ≠ a)
    {α : ℂ} (hα : α ^ 3 = a) :
    (∀ {y : ℂ}, y ∈ F⟮α⟯ → y ^ 3 = α → ∃ z ∈ F, z ^ 3 = a) ∧
    (∀ {b y : ℂ}, b ∈ F → y ∈ F⟮α⟯ → ∀ r : Fin 3, b = y ^ 3 * α ^ (r : ℕ) →
      ∃ z ∈ F, b ^ 3 = z ^ 3 * a ^ (r : ℕ)) := by
  obtain ⟨τ, hτ_gen, hτ_cube, hfixed, _⟩ := cubic_step_aux F hζ haF hno hα
  have hα_mem : α ∈ F⟮α⟯ := IntermediateField.mem_adjoin_simple_self F α
  have hτ_α : (τ ⟨α, hα_mem⟩ : ℂ) = zeta3 * α := hτ_gen
  have hτ2_α : (τ (τ ⟨α, hα_mem⟩) : ℂ) = zeta3 ^ 2 * α := by
    have hsplit : τ ⟨α, hα_mem⟩ = algebraMap F F⟮α⟯ ⟨zeta3, hζ⟩ * ⟨α, hα_mem⟩ :=
      Subtype.ext hτ_gen
    rw [hsplit, map_mul, τ.commutes]
    change zeta3 * (τ ⟨α, hα_mem⟩ : ℂ) = _
    rw [hτ_α]; ring
  have norm_mem (y : F⟮α⟯) : ((y * τ y * τ (τ y) : F⟮α⟯) : ℂ) ∈ F := by
    refine hfixed (y * τ y * τ (τ y)) ?_
    rw [map_mul, map_mul, hτ_cube]; ring
  refine ⟨?_, ?_⟩
  · intro y hyF hy3
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    refine ⟨((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ), norm_mem ysub, ?_⟩
    have hy3sub : ysub ^ 3 = ⟨α, hα_mem⟩ := Subtype.ext hy3
    have h1 : (τ ysub : ℂ) ^ 3 = zeta3 * α := by
      have : (τ ysub) ^ 3 = τ (ysub ^ 3) := (map_pow τ ysub 3).symm
      rw [← Subalgebra.coe_pow, this, hy3sub, hτ_α]
    have h2 : (τ (τ ysub) : ℂ) ^ 3 = zeta3 ^ 2 * α := by
      have : (τ (τ ysub)) ^ 3 = τ (τ (ysub ^ 3)) := by rw [map_pow, map_pow]
      rw [← Subalgebra.coe_pow, this, hy3sub, hτ2_α]
    have hy_coe : (ysub : ℂ) = y := rfl
    calc (((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ) ^ 3)
        = (ysub : ℂ) ^ 3 * (τ ysub : ℂ) ^ 3 * (τ (τ ysub) : ℂ) ^ 3 := by
          change ((ysub : ℂ) * (τ ysub : ℂ) * (τ (τ ysub) : ℂ)) ^ 3 = _
          ring
      _ = α * (zeta3 * α) * (zeta3 ^ 2 * α) := by rw [hy_coe, hy3, h1, h2]
      _ = zeta3 ^ 3 * α ^ 3 := by ring
      _ = a := by rw [zeta3_cubed, one_mul, hα]
  · intro b y hbF hyF r hbr
    let ysub : F⟮α⟯ := ⟨y, hyF⟩
    refine ⟨((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ), norm_mem ysub, ?_⟩
    let bsub : F⟮α⟯ := algebraMap F F⟮α⟯ ⟨b, hbF⟩
    let αsub : F⟮α⟯ := ⟨α, hα_mem⟩
    have hsub : bsub = ysub ^ 3 * αsub ^ (r : ℕ) := Subtype.ext hbr
    have hτ_b : τ bsub = bsub := τ.commutes ⟨b, hbF⟩
    have h1 : bsub = τ (ysub ^ 3 * αsub ^ (r : ℕ)) := by rw [← hsub, hτ_b]
    have h2 : bsub = τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) := by rw [← h1, hτ_b]
    have hb3_sub : bsub ^ 3 = (ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
        τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) := by
      calc bsub ^ 3 = bsub * bsub * bsub := by ring
        _ = (ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
            τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) :=
          congrArg₂ (· * ·) (congrArg₂ (· * ·) hsub h1) h2
    have hcoe : b ^ 3 = (((ysub ^ 3 * αsub ^ (r : ℕ)) * τ (ysub ^ 3 * αsub ^ (r : ℕ)) *
        τ (τ (ysub ^ 3 * αsub ^ (r : ℕ))) : F⟮α⟯) : ℂ) :=
      congrArg (fun x : F⟮α⟯ => (x : ℂ)) hb3_sub
    rw [hcoe]
    simp only [map_mul, map_pow]
    change y ^ 3 * α ^ (r : ℕ) * ((τ ysub : ℂ) ^ 3 * (τ αsub : ℂ) ^ (r : ℕ)) *
        ((τ (τ ysub) : ℂ) ^ 3 * (τ (τ αsub) : ℂ) ^ (r : ℕ)) = _
    rw [hτ_α, hτ2_α]
    calc y ^ 3 * α ^ (r : ℕ) * ((τ ysub : ℂ) ^ 3 * (zeta3 * α) ^ (r : ℕ)) *
          ((τ (τ ysub) : ℂ) ^ 3 * (zeta3 ^ 2 * α) ^ (r : ℕ))
        = (y * (τ ysub : ℂ) * (τ (τ ysub) : ℂ)) ^ 3 * (zeta3 ^ 3) ^ (r : ℕ) * (α ^ 3) ^ (r : ℕ) := by ring
      _ = ((ysub * τ ysub * τ (τ ysub) : F⟮α⟯) : ℂ) ^ 3 * a ^ (r : ℕ) := by
          rw [zeta3_cubed, one_pow, mul_one, hα]; rfl

theorem norm_cube_tower (F : ℕ → IntermediateField ℚ ℂ) (α : ℕ → ℂ)
    (hζ : zeta3 ∈ F 0) (hα0 : α 0 ∈ F 0) (hα0_ne : α 0 ≠ 0)
    (hno0 : ∀ c ∈ F 0, c ^ 3 ≠ α 0)
    (hstep : ∀ k, α (k + 1) ^ 3 = α k)
    (hfield : ∀ k, F (k + 1) = ((F k)⟮α (k + 1)⟯).restrictScalars ℚ) :
    (∀ k c, c ∈ F k → c ^ 3 ≠ α k) ∧
    (∀ k {b : ℂ}, b ∈ F 0 → b ≠ 0 → ∀ y ∈ F k, y ^ 3 = b →
      ∃ r : Fin 3, ∃ c ∈ F 0, b = c ^ 3 * (α 0) ^ (r : ℕ)) := by
  have hle : ∀ k, F 0 ≤ F k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hfield k]
      intro x hx
      exact mem_adjoin_simple_of_mem (ih hx)
  have hζk : ∀ k, zeta3 ∈ F k := fun k => hle k hζ
  have hαk : ∀ k, α k ∈ F k := by
    intro k
    cases k with
    | zero => exact hα0
    | succ m =>
      rw [hfield m]
      exact IntermediateField.mem_adjoin_simple_self (F m) (α (m + 1))
  have hno_k : ∀ k c, c ∈ F k → c ^ 3 ≠ α k := by
    intro k
    induction k with
    | zero => exact hno0
    | succ k ih =>
      intro c hc hcube
      rw [hfield k] at hc
      obtain ⟨z, hzF, hz3⟩ := (norm3_step (F k) (hζk k) (hαk k) ih (hstep k)).1 hc hcube
      exact ih z hzF hz3
  refine ⟨hno_k, ?_⟩
  intro k
  induction k with
  | zero =>
    intro b _ _ y hy0 hy
    exact ⟨0, y, hy0, by simpa using hy.symm⟩
  | succ m ih =>
    intro b hb0 hbne y hym hy
    rw [hfield m] at hym
    obtain ⟨r, c, hcF, hbc⟩ := cube_descent_step (F m) (hζk m) (hαk m) (hno_k m) (hstep m)
      (hle m hb0) hym hy
    fin_cases r
    · simp only [pow_zero, mul_one] at hbc
      exact ih hb0 hbne c hcF hbc.symm
    · cases m with
      | zero => exact ⟨1, c, hcF, hbc⟩
      | succ j =>
        rw [hfield j] at hcF
        obtain ⟨z, hzF, hzb⟩ := (norm3_step (F j) (hζk j) (hαk j) (hno_k j) (hstep j)).2
          (hle j hb0) hcF ⟨1, by decide⟩ hbc
        have hz_ne : z ≠ 0 := by
          intro hz0
          rw [hz0] at hzb
          simp at hzb
          exact hbne hzb
        have hc_cube : (b / z) ^ 3 = α j := by
          have hzb' : b ^ 3 = z ^ 3 * α j := by simpa using hzb
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hz_ne)]
          linear_combination hzb'
        exact False.elim (hno_k j (b / z) ((F j).div_mem (hle j hb0) hzF) hc_cube)
    · cases m with
      | zero => exact ⟨2, c, hcF, hbc⟩
      | succ j =>
        rw [hfield j] at hcF
        obtain ⟨z, hzF, hzb⟩ := (norm3_step (F j) (hζk j) (hαk j) (hno_k j) (hstep j)).2
          (hle j hb0) hcF ⟨2, by decide⟩ hbc
        have hc_cube : (α j * z / b) ^ 3 = α j := by
          simp only at hzb
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hbne)]
          calc (α j * z) ^ 3 = α j * (z ^ 3 * α j ^ 2) := by ring
            _ = α j * b ^ 3 := by rw [← hzb]
        exact False.elim (hno_k j (α j * z / b)
          ((F j).div_mem ((F j).mul_mem (hαk j) hzF) (hle j hb0)) hc_cube)

/-! ## Integral structure `R_int = ℤ[i, ζ_9]`, `18 * x ∈ R_int`, and modular non-cubicity -/

def R_int : Subring ℂ := Subring.closure ({I, zeta9} : Set ℂ)
def R2_int : Subring ℂ := Subring.closure ({zeta9} : Set ℂ)

theorem I_mem_R_int : I ∈ R_int := Subring.subset_closure (by simp)
theorem zeta9_mem_R_int : zeta9 ∈ R_int := Subring.subset_closure (by simp)

theorem zeta3_mem_R_int : zeta3 ∈ R_int := by
  unfold zeta3
  exact R_int.pow_mem zeta9_mem_R_int 3

theorem R2_int_le_R_int : R2_int ≤ R_int := by
  rw [R2_int, Subring.closure_le]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst hz
  exact zeta9_mem_R_int

theorem alphaY_eq_unit :
    alphaY = zeta9 - zeta9 ^ 2 + zeta9 ^ 3 - zeta9 ^ 4 + zeta9 ^ 5 := by
  rw [alphaY_eq, div_eq_iff one_add_zeta9_pow_eight_ne_zero]
  linear_combination -(1 - zeta9 + zeta9 ^ 2 - zeta9 ^ 3 + zeta9 ^ 4) * zeta9_pow_nine

theorem alphaY_mem_R_int : alphaY ∈ R_int := by
  rw [alphaY_eq_unit]
  exact R_int.add_mem
    (R_int.sub_mem
      (R_int.add_mem (R_int.sub_mem zeta9_mem_R_int (R_int.pow_mem zeta9_mem_R_int 2))
        (R_int.pow_mem zeta9_mem_R_int 3))
      (R_int.pow_mem zeta9_mem_R_int 4))
    (R_int.pow_mem zeta9_mem_R_int 5)

private lemma isIntegral_map_ringHom {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  obtain ⟨p, hpm, hp0⟩ := hx
  refine ⟨p, hpm, ?_⟩
  have h1 : eval₂ (algebraMap ℤ B) (f x) p = f (eval₂ (algebraMap ℤ A) x p) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [h1, hp0, map_zero]

private lemma star_zeta3 : starRingEnd ℂ zeta3 = zeta3 ^ 2 := by
  have hc : starRingEnd ℂ zeta3 = (-1 - Real.sqrt 3 * I) / 2 := by
    rw [zeta3_eq]
    simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    ring
  rw [hc]
  have h1 : ((-1 - (Real.sqrt 3 : ℂ) * I) / 2) = -zeta3 - 1 := by
    rw [zeta3_eq]; ring
  rw [h1]
  linear_combination -zeta3_sq_add

private lemma rat_isIntegral_int {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) : ∃ z : ℤ, q = z := by
  have hq' : IsIntegral ℤ q := by
    obtain ⟨p, hpm, hp0⟩ := hq
    refine ⟨p, hpm, (algebraMap ℚ ℂ).injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hc]
    exact hp0
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  exact ⟨z, hz.symm⟩

private lemma rat_basis_K1_linearIndependent :
    LinearIndependent ℚ ![1, zeta3] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
  have hf' : (f 0 : ℂ) + (f 1 : ℂ) * ((-1 + Real.sqrt 3 * I) / 2) = 0 := by
    simpa [Algebra.smul_def, zeta3_eq] using hf
  have him := congrArg Complex.im hf'
  simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, add_zero, zero_add, mul_one, Complex.zero_im] at him
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hf1_real : (f 1 : ℝ) = 0 := by
    have : (f 1 : ℝ) * (Real.sqrt 3 / 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have hf1 : f 1 = 0 := by exact_mod_cast hf1_real
  have hf0_C : (f 0 : ℂ) = 0 := by simpa [hf1] using hf'
  have hf0 : f 0 = 0 := by exact_mod_cast hf0_C
  intro i
  fin_cases i <;> assumption

private lemma K1_coords_unique {a1 b1 a2 b2 : ℚ}
    (h : (a1 : ℂ) + b1 * zeta3 = (a2 : ℂ) + b2 * zeta3) : a1 = a2 ∧ b1 = b2 := by
  have h0 := Fintype.linearIndependent_iff.mp rat_basis_K1_linearIndependent
    ![a1 - a2, b1 - b2] (by
      rw [Fin.sum_univ_two]
      simp [Algebra.smul_def]
      linear_combination h)
  exact ⟨sub_eq_zero.mp (h0 0), sub_eq_zero.mp (h0 1)⟩

private lemma three_mul_of_isIntegral_K1 {u v : ℚ} (huv : IsIntegral ℤ ((u : ℂ) + v * zeta3)) :
    ∃ a b : ℤ, 3 * u = a ∧ 3 * v = b := by
  let y : ℂ := u + v * zeta3
  have hy_star : IsIntegral ℤ (starRingEnd ℂ y) := isIntegral_map_ringHom (starRingEnd ℂ) huv
  have hq : ∀ r : ℚ, starRingEnd ℂ (r : ℂ) = (r : ℂ) := fun r => map_ratCast (starRingEnd ℂ) r
  have hsum1 : (y + starRingEnd ℂ y) = ((2 * u - v : ℚ) : ℂ) := by
    dsimp [y]
    simp only [map_add, map_mul, hq u, hq v, star_zeta3]
    push_cast
    linear_combination (v : ℂ) * zeta3_sq_add
  obtain ⟨m1, hm1⟩ := rat_isIntegral_int (hsum1 ▸ huv.add hy_star)
  have hz_int : IsIntegral ℤ zeta3 := ⟨X ^ 2 + X + 1, by monicity!, by simpa using zeta3_sq_add⟩
  have hyz : IsIntegral ℤ (y * (-zeta3 ^ 2)) := huv.mul (hz_int.pow 2).neg
  have hsum2 : (y * (-zeta3 ^ 2) + starRingEnd ℂ (y * (-zeta3 ^ 2))) = ((u - 2 * v : ℚ) : ℂ) := by
    dsimp [y]
    simp only [map_mul, map_neg, map_pow, map_add, hq u, hq v, star_zeta3]
    push_cast
    rw [show (zeta3 ^ 2) ^ 2 = zeta3 * zeta3 ^ 3 by ring, zeta3_cubed, mul_one]
    linear_combination -(u : ℂ) * zeta3_sq_add - 2 * (v : ℂ) * zeta3_cubed
  obtain ⟨m2, hm2⟩ := rat_isIntegral_int
    (hsum2 ▸ hyz.add (isIntegral_map_ringHom (starRingEnd ℂ) hyz))
  refine ⟨2 * m1 - m2, m1 - 2 * m2, ?_, ?_⟩
  · push_cast [← hm1, ← hm2]; ring
  · push_cast [← hm1, ← hm2]; ring

private lemma mem_K1_basis (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)) :
    ∃ u v : ℚ, z = (u : ℂ) + (v : ℂ) * zeta3 := by
  let S1 : Subalgebra ℚ ℂ := {
    carrier := Submodule.span ℚ ({1, zeta3} : Set ℂ)
    add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun q => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ q (Submodule.subset_span (by simp))
    mul_mem' := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem u0 hu0 =>
        induction hv using Submodule.span_induction with
        | mem v0 hv0 =>
          have hz2 : zeta3 ^ 2 = -zeta3 - 1 := by linear_combination zeta3_sq_add
          rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · rw [← sq, hz2, sub_eq_add_neg]
            exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
              (Submodule.neg_mem _ (Submodule.subset_span (by simp)))
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul q _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ih
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
      | smul q _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ih
  }
  have hS1_fin : Module.Finite ℚ S1 := by
    change Module.Finite ℚ (Submodule.span ℚ ({1, zeta3} : Set ℂ))
    exact Module.Finite.span_of_finite ℚ (by simp)
  let F1 : IntermediateField ℚ ℂ := {
    S1 with
    inv_mem' := fun u huS => by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · let mulu : S1 →ₗ[ℚ] S1 := LinearMap.mulLeft ℚ ⟨u, huS⟩
        have hinj : Function.Injective mulu := fun p q hpq => by
          have : u * (p : ℂ) = u * (q : ℂ) := congrArg Subtype.val hpq
          exact Subtype.ext (mul_left_cancel₀ hu0 this)
        obtain ⟨y, hy⟩ := mulu.surjective_of_injective hinj 1
        have hy_eq : u * (y : ℂ) = 1 := congrArg Subtype.val hy
        rw [inv_eq_of_mul_eq_one_right hy_eq]; exact y.2
  }
  have hle1 : IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ≤ F1 := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw; simp at hw; subst hw; exact Submodule.subset_span (by simp)
  have hzS : z ∈ Submodule.span ℚ ({1, zeta3} : Set ℂ) := hle1 hz
  rw [show ({1, zeta3} : Set ℂ) = Set.range ![1, zeta3] by ext w; simp; tauto] at hzS
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hzS
  refine ⟨w 0, w 1, ?_⟩
  rw [← hw]; simp [Finsupp.sum_fintype, Fin.sum_univ_two, Algebra.smul_def]

private lemma mod7_cubic_obstruction (a b : ℤ)
    (hz0 : a ^ 3 + b ^ 3 - 3 * a * b ^ 2 = 0)
    (hz1 : 3 * a ^ 2 * b - 3 * a * b ^ 2 = 27) : False := by
  let φ : ℤ →+* ZMod 7 := Int.castRingHom (ZMod 7)
  have hid : (a + 2 * b) ^ 3 - 54 =
      (a ^ 3 + b ^ 3 - 3 * a * b ^ 2) + (3 * a ^ 2 * b - 3 * a * b ^ 2 - 27) * 2 +
        7 * (3 * a * b ^ 2 + b ^ 3) := by ring
  rw [hz0, hz1] at hid
  have hsub : (a + 2 * b) ^ 3 - 54 = 7 * (3 * a * b ^ 2 + b ^ 3) := by linarith
  have hmap := congrArg φ hsub
  have h7 : φ 7 = 0 := by decide
  have h54 : φ 54 = 5 := by decide
  rw [map_sub, map_pow, map_mul, h7, zero_mul, h54, sub_eq_zero] at hmap
  have hdec : ∀ x : ZMod 7, x ^ 3 ≠ 5 := by decide
  exact hdec (φ (a + 2 * b)) hmap

private lemma not_cube_zeta3_K1 :
    ∀ c ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ), c ^ 3 ≠ zeta3 := by
  intro c hc hcube
  have hz_int : IsIntegral ℤ zeta3 := ⟨X ^ 2 + X + 1, by monicity!, by simpa using zeta3_sq_add⟩
  have hc_int : IsIntegral ℤ c := IsIntegral.of_pow (by decide) (hcube ▸ hz_int)
  obtain ⟨u, v, rfl⟩ := mem_K1_basis c hc
  obtain ⟨a, b, ha, hb⟩ := three_mul_of_isIntegral_K1 hc_int
  have h3c : (3 : ℂ) * (u + v * zeta3) = (a : ℂ) + b * zeta3 := by
    have haC : (3 : ℂ) * u = a := by exact_mod_cast ha
    have hbC : (3 : ℂ) * v = b := by exact_mod_cast hb
    linear_combination haC + zeta3 * hbC
  have hexp : ((a : ℂ) + b * zeta3) ^ 3 = (27 : ℂ) * zeta3 := by
    rw [← h3c, mul_pow, hcube, show (3 : ℂ) ^ 3 = 27 by norm_num]
  let A : ℤ := a ^ 3 + b ^ 3 - 3 * a * b ^ 2
  let B : ℤ := 3 * a ^ 2 * b - 3 * a * b ^ 2
  have hred : ((a : ℂ) + b * zeta3) ^ 3 = (A : ℂ) + (B : ℂ) * zeta3 := by
    dsimp [A, B]
    push_cast
    linear_combination (3 * (a : ℂ) * b ^ 2) * zeta3_sq_add + (b : ℂ) ^ 3 * zeta3_cubed
  have hcoord := K1_coords_unique (a1 := (A : ℚ)) (b1 := (B : ℚ)) (a2 := 0) (b2 := 27)
    (by
      have heq := hred.symm.trans hexp
      simpa using heq)
  have hz0 : a ^ 3 + b ^ 3 - 3 * a * b ^ 2 = 0 := by exact_mod_cast hcoord.1
  have hz1 : 3 * a ^ 2 * b - 3 * a * b ^ 2 = 27 := by exact_mod_cast hcoord.2
  exact mod7_cubic_obstruction a b hz0 hz1

/-! ### Degree-6 cyclotomic subfield `K2 = ℚ(ζ_9)` and `I ∉ K2` -/

def evalZ (A : Type*) [CommRing A] (z : A) (c : Fin 6 → ℤ) : A :=
  ∑ b : Fin 6, (c b : A) * z ^ (b : ℕ)

lemma evalZ_add {A : Type*} [CommRing A] (z : A) (c₁ c₂ : Fin 6 → ℤ) :
    evalZ A z (c₁ + c₂) = evalZ A z c₁ + evalZ A z c₂ := by
  simp only [evalZ, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma evalZ_smul {A : Type*} [CommRing A] (z : A) (k : ℤ) (c : Fin 6 → ℤ) :
    evalZ A z (k • c) = (k : A) * evalZ A z c := by
  simp only [evalZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, Finset.mul_sum]

def stepZ6 (c : Fin 6 → ℤ) : Fin 6 → ℤ
  | 0 => -c 5
  | 1 => c 0
  | 2 => c 1
  | 3 => c 2 - c 5
  | 4 => c 3
  | 5 => c 4

lemma evalZ_stepZ6 {A : Type*} [CommRing A] {z : A} (hz : z ^ 6 + z ^ 3 + 1 = 0)
    (c : Fin 6 → ℤ) :
    evalZ A z (stepZ6 c) = evalZ A z c * z := by
  simp only [evalZ, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    mul_one, stepZ6, Int.cast_neg, Int.cast_sub]
  change (-c 5 : A) + (c 0 : A) * z + (c 1 : A) * z ^ 2 + ((c 2 : A) - c 5) * z ^ 3 +
      (c 3 : A) * z ^ 4 + (c 4 : A) * z ^ 5 =
    ((c 0 : A) + c 1 * z + c 2 * z ^ 2 + c 3 * z ^ 3 + c 4 * z ^ 4 + c 5 * z ^ 5) * z
  linear_combination -(c 5 : A) * hz

def mulTablesZ (c₁ c₂ : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ∑ b : Fin 6, c₁ b • (stepZ6^[b.1] c₂)

lemma evalZ_mulTablesZ {A : Type*} [CommRing A] {z : A} (hz : z ^ 6 + z ^ 3 + 1 = 0)
    (c₁ c₂ : Fin 6 → ℤ) :
    evalZ A z (mulTablesZ c₁ c₂) = evalZ A z c₁ * evalZ A z c₂ := by
  have hiter (k : ℕ) : evalZ A z (stepZ6^[k] c₂) = evalZ A z c₂ * z ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', evalZ_stepZ6 hz, ih, pow_succ]
      ring
  have hsum : ∀ s : Finset (Fin 6),
      evalZ A z (∑ b ∈ s, c₁ b • (stepZ6^[b.1] c₂)) =
      ∑ b ∈ s, (c₁ b : A) * evalZ A z (stepZ6^[b.1] c₂) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [evalZ]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, evalZ_add, evalZ_smul, ih]
  unfold mulTablesZ
  rw [hsum Finset.univ]
  simp_rw [hiter]
  unfold evalZ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma mem_K2_decomp (y : ℂ) (hy : y ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)) :
    ∃ y0 y1 y2 : ℂ,
      y0 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      y1 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      y2 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      y = y0 + y1 * zeta9 + y2 * zeta9 ^ 2 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  let K2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)
  have hz3_K1 : zeta3 ∈ K1 := subset_adjoin ℚ ({zeta3} : Set ℂ) (by simp)
  have hz9_int : IsIntegral K1 zeta9 := by
    refine ⟨X ^ 3 - C ⟨zeta3, hz3_K1⟩, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    unfold zeta3; ring
  let fpoly : K1[X] := X ^ 3 - C ⟨zeta3, hz3_K1⟩
  have hf_irr : Irreducible fpoly :=
    irreducible_X_pow_three_sub (fun ⟨c, hc⟩ he =>
      not_cube_zeta3_K1 c hc (congrArg Subtype.val he))
  have hmin : minpoly K1 zeta9 = fpoly :=
    (minpoly.eq_of_irreducible_of_monic hf_irr (by simp [fpoly]; unfold zeta3; ring)
      (monic_X_pow_sub_C _ (by decide))).symm
  let pb := IntermediateField.adjoin.powerBasis hz9_int
  have hdim : pb.dim = 3 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    dsimp [fpoly]; compute_degree!
  have hK2_le : K2 ≤ (K1⟮zeta9⟯).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact IntermediateField.mem_adjoin_simple_self K1 zeta9
  let ys : K1⟮zeta9⟯ := ⟨y, hK2_le hy⟩
  have hy_rep := (pb.basis.sum_repr ys).symm
  let e : Fin 3 ≃ Fin pb.dim := (Fin.castOrderIso hdim.symm).toEquiv
  have e0 : e 0 = ⟨0, by omega⟩ := Fin.ext (by simp [e])
  have e1 : e 1 = ⟨1, by omega⟩ := Fin.ext (by simp [e])
  have e2 : e 2 = ⟨2, by omega⟩ := Fin.ext (by simp [e])
  let c0 := pb.basis.repr ys (e 0)
  let c1 := pb.basis.repr ys (e 1)
  let c2 := pb.basis.repr ys (e 2)
  refine ⟨c0.1, c1.1, c2.1, c0.2, c1.2, c2.2, ?_⟩
  have hcoe := congrArg (fun z : K1⟮zeta9⟯ => (z : ℂ)) hy_rep
  change y = _ at hcoe
  rw [← e.sum_comp, Fin.sum_univ_three] at hcoe
  have hb (k : ℕ) (hk : k < pb.dim) :
      ((pb.basis ⟨k, hk⟩ : K1⟮zeta9⟯) : ℂ) = zeta9 ^ k := by
    rw [pb.basis_eq_pow]; rfl
  have hsmul (a : K1) (b : K1⟮zeta9⟯) : ((a • b : K1⟮zeta9⟯) : ℂ) = (a : ℂ) * (b : ℂ) := rfl
  have hadd (a b : K1⟮zeta9⟯) : ((a + b : K1⟮zeta9⟯) : ℂ) = (a : ℂ) + (b : ℂ) := rfl
  rw [hcoe, e0, e1, e2]
  simp only [hadd, hsmul, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega),
    pow_zero, mul_one, pow_one]
  rfl

private lemma K1_zeta9_linearIndependent :
    ∀ y0 y1 y2 : ℂ,
      y0 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) →
      y1 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) →
      y2 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) →
      y0 + y1 * zeta9 + y2 * zeta9 ^ 2 = 0 →
      y0 = 0 ∧ y1 = 0 ∧ y2 = 0 := by
  intro y0 y1 y2 hy0 hy1 hy2 hsum
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  have hz3_K1 : zeta3 ∈ K1 := subset_adjoin ℚ ({zeta3} : Set ℂ) (by simp)
  have hz9_int : IsIntegral K1 zeta9 := by
    refine ⟨X ^ 3 - C ⟨zeta3, hz3_K1⟩, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; unfold zeta3; ring
  let fpoly : K1[X] := X ^ 3 - C ⟨zeta3, hz3_K1⟩
  have hf_irr : Irreducible fpoly :=
    irreducible_X_pow_three_sub (fun ⟨c, hc⟩ he =>
      not_cube_zeta3_K1 c hc (congrArg Subtype.val he))
  have hmin : minpoly K1 zeta9 = fpoly :=
    (minpoly.eq_of_irreducible_of_monic hf_irr (by simp [fpoly]; unfold zeta3; ring)
      (monic_X_pow_sub_C _ (by decide))).symm
  let pb := IntermediateField.adjoin.powerBasis hz9_int
  have hdim : pb.dim = 3 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]
    dsimp [fpoly]; compute_degree!
  let coeffs : Fin pb.dim → K1 := fun i =>
    if i.1 = 0 then ⟨y0, hy0⟩ else if i.1 = 1 then ⟨y1, hy1⟩ else ⟨y2, hy2⟩
  have hlin0 : ∑ i : Fin pb.dim, coeffs i • pb.basis i = 0 := by
    apply Subtype.ext
    let e : Fin 3 ≃ Fin pb.dim := (Fin.castOrderIso hdim.symm).toEquiv
    rw [← e.sum_comp]
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, Fin.sum_univ_three]
    have hb (k : ℕ) (hk : k < pb.dim) :
        ((pb.basis ⟨k, hk⟩ : K1⟮zeta9⟯) : ℂ) = zeta9 ^ k := by
      rw [pb.basis_eq_pow]; rfl
    have hsmul (a : K1) (b : K1⟮zeta9⟯) : ((a • b : K1⟮zeta9⟯) : ℂ) = (a : ℂ) * (b : ℂ) := rfl
    have hadd (a b : K1⟮zeta9⟯) : ((a + b : K1⟮zeta9⟯) : ℂ) = (a : ℂ) + (b : ℂ) := rfl
    have e0 : e 0 = ⟨0, by omega⟩ := Fin.ext (by simp [e])
    have e1 : e 1 = ⟨1, by omega⟩ := Fin.ext (by simp [e])
    have e2 : e 2 = ⟨2, by omega⟩ := Fin.ext (by simp [e])
    rw [e0, e1, e2]
    simp only [hadd, hsmul, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega)]
    have hc0 : (coeffs ⟨0, by omega⟩ : ℂ) = y0 := by simp [coeffs]
    have hc1 : (coeffs ⟨1, by omega⟩ : ℂ) = y1 := by simp [coeffs]
    have hc2 : (coeffs ⟨2, by omega⟩ : ℂ) = y2 := by simp [coeffs]
    rw [hc0, hc1, hc2, pow_zero, mul_one, pow_one]
    exact hsum
  have hzero := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent coeffs hlin0
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Subtype.val (hzero ⟨0, by omega⟩); simpa [coeffs] using this
  · have := congrArg Subtype.val (hzero ⟨1, by omega⟩); simpa [coeffs] using this
  · have := congrArg Subtype.val (hzero ⟨2, by omega⟩); simpa [coeffs] using this

private lemma rat_basis_K2_linearIndependent :
    LinearIndependent ℚ (fun b : Fin 6 => zeta9 ^ (b : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  have hz3_K1 : zeta3 ∈ K1 := subset_adjoin ℚ ({zeta3} : Set ℂ) (by simp)
  let y0 : ℂ := (f 0 : ℂ) + (f 3 : ℂ) * zeta3
  let y1 : ℂ := (f 1 : ℂ) + (f 4 : ℂ) * zeta3
  let y2 : ℂ := (f 2 : ℂ) + (f 5 : ℂ) * zeta3
  have hy0 : y0 ∈ K1 := K1.add_mem (algebraMap ℚ K1 (f 0)).2
    (K1.mul_mem (algebraMap ℚ K1 (f 3)).2 hz3_K1)
  have hy1 : y1 ∈ K1 := K1.add_mem (algebraMap ℚ K1 (f 1)).2
    (K1.mul_mem (algebraMap ℚ K1 (f 4)).2 hz3_K1)
  have hy2 : y2 ∈ K1 := K1.add_mem (algebraMap ℚ K1 (f 2)).2
    (K1.mul_mem (algebraMap ℚ K1 (f 5)).2 hz3_K1)
  have hsum : y0 + y1 * zeta9 + y2 * zeta9 ^ 2 = 0 := by
    rw [Fin.sum_univ_six] at hf
    simp only [Algebra.smul_def, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hf
    change (f 0 : ℂ) + (f 1 : ℂ) * zeta9 + (f 2 : ℂ) * zeta9 ^ 2 +
        (f 3 : ℂ) * zeta9 ^ 3 + (f 4 : ℂ) * zeta9 ^ 4 + (f 5 : ℂ) * zeta9 ^ 5 = 0 at hf
    have hz4 : zeta9 ^ 4 = zeta3 * zeta9 := by unfold zeta3; ring
    have hz5 : zeta9 ^ 5 = zeta3 * zeta9 ^ 2 := by unfold zeta3; ring
    dsimp [y0, y1, y2]
    rw [show zeta3 = zeta9 ^ 3 from rfl]
    linear_combination hf
  obtain ⟨h0, h1, h2⟩ := K1_zeta9_linearIndependent y0 y1 y2 hy0 hy1 hy2 hsum
  obtain ⟨hf0, hf3⟩ := K1_coords_unique (a2 := 0) (b2 := 0) (by simpa [y0] using h0)
  obtain ⟨hf1, hf4⟩ := K1_coords_unique (a2 := 0) (b2 := 0) (by simpa [y1] using h1)
  obtain ⟨hf2, hf5⟩ := K1_coords_unique (a2 := 0) (b2 := 0) (by simpa [y2] using h2)
  intro b
  fin_cases b <;> assumption

private lemma evalZ_C_unique {c₁ c₂ : Fin 6 → ℤ}
    (h : evalZ ℂ zeta9 c₁ = evalZ ℂ zeta9 c₂) : c₁ = c₂ := by
  have h0 := Fintype.linearIndependent_iff.mp rat_basis_K2_linearIndependent
    (fun b => ((c₁ b - c₂ b : ℤ) : ℚ)) (by
      simp only [Algebra.smul_def, eq_ratCast]
      have hd : ∑ b : Fin 6, ((c₁ b - c₂ b : ℤ) : ℂ) * zeta9 ^ (b : ℕ) = 0 := by
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr h
      simpa using hd)
  ext b
  have hb : (c₁ b : ℚ) - (c₂ b : ℚ) = 0 := by simpa using h0 b
  exact_mod_cast sub_eq_zero.mp hb

private lemma eval₂_add_mul_zeta9 (y0 y1 y2 : ℂ)
    (hy0 : y0 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ))
    (hy1 : y1 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ))
    (hy2 : y2 ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ))
    (p : ℤ[X]) :
    ∃ A B C : ℂ,
      A ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      B ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      C ∈ IntermediateField.adjoin ℚ ({zeta3} : Set ℂ) ∧
      ∀ j : Fin 3,
        p.eval₂ (algebraMap ℤ ℂ)
          (y0 + y1 * (zeta3 ^ (j : ℕ) * zeta9) + y2 * (zeta3 ^ (j : ℕ) * zeta9) ^ 2) =
        A + B * (zeta3 ^ (j : ℕ) * zeta9) + C * (zeta3 ^ (j : ℕ) * zeta9) ^ 2 := by
  let K1 := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  have hz3_K1 : zeta3 ∈ K1 := subset_adjoin ℚ ({zeta3} : Set ℂ) (by simp)
  have hpow : ∀ n : ℕ, ∃ A B C : ℂ, A ∈ K1 ∧ B ∈ K1 ∧ C ∈ K1 ∧ ∀ j : Fin 3,
      (y0 + y1 * (zeta3 ^ (j : ℕ) * zeta9) + y2 * (zeta3 ^ (j : ℕ) * zeta9) ^ 2) ^ n =
        A + B * (zeta3 ^ (j : ℕ) * zeta9) + C * (zeta3 ^ (j : ℕ) * zeta9) ^ 2 := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, 0, K1.one_mem, K1.zero_mem, K1.zero_mem, fun _ => by simp⟩
    | succ n ih =>
      obtain ⟨A, B, C, hA, hB, hC, hspec⟩ := ih
      refine ⟨A * y0 + (B * y2 + C * y1) * zeta3,
        A * y1 + B * y0 + C * y2 * zeta3,
        A * y2 + B * y1 + C * y0,
        K1.add_mem (K1.mul_mem hA hy0)
          (K1.mul_mem (K1.add_mem (K1.mul_mem hB hy2) (K1.mul_mem hC hy1)) hz3_K1),
        K1.add_mem (K1.add_mem (K1.mul_mem hA hy1) (K1.mul_mem hB hy0))
          (K1.mul_mem (K1.mul_mem hC hy2) hz3_K1),
        K1.add_mem (K1.add_mem (K1.mul_mem hA hy2) (K1.mul_mem hB hy1)) (K1.mul_mem hC hy0),
        fun j => ?_⟩
      let w : ℂ := zeta3 ^ (j : ℕ) * zeta9
      have hw3 : w ^ 3 = zeta3 := by
        dsimp [w]
        rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, zeta3_cubed, one_pow, one_mul]
        rfl
      rw [pow_succ, hspec j]
      change (A + B * w + C * w ^ 2) * (y0 + y1 * w + y2 * w ^ 2) = _
      linear_combination (B * y2 + C * y1 + C * y2 * w) * hw3
  choose Afn Bfn Cfn hspec using hpow
  refine ⟨∑ n ∈ p.support, (p.coeff n : ℂ) * Afn n,
    ∑ n ∈ p.support, (p.coeff n : ℂ) * Bfn n,
    ∑ n ∈ p.support, (p.coeff n : ℂ) * Cfn n, ?_, ?_, ?_, fun j => ?_⟩
  · exact sum_mem fun n _ => K1.mul_mem (intCast_mem K1 (p.coeff n)) (hspec n).1
  · exact sum_mem fun n _ => K1.mul_mem (intCast_mem K1 (p.coeff n)) (hspec n).2.1
  · exact sum_mem fun n _ => K1.mul_mem (intCast_mem K1 (p.coeff n)) (hspec n).2.2.1
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ e ∈ p.support, (algebraMap ℤ ℂ) (p.coeff e) *
            (y0 + y1 * (zeta3 ^ (j : ℕ) * zeta9) + y2 * (zeta3 ^ (j : ℕ) * zeta9) ^ 2) ^ e
        = ∑ e ∈ p.support, (p.coeff e : ℂ) *
            (Afn e + Bfn e * (zeta3 ^ (j : ℕ) * zeta9) + Cfn e * (zeta3 ^ (j : ℕ) * zeta9) ^ 2) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [eq_intCast, (hspec e).2.2.2 j]
      _ = (∑ e ∈ p.support, (p.coeff e : ℂ) * Afn e) +
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Bfn e) * (zeta3 ^ (j : ℕ) * zeta9) +
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Cfn e) * (zeta3 ^ (j : ℕ) * zeta9) ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

private lemma nine_mul_mem_R2_int {y : ℂ}
    (hy : y ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)) (hy_int : IsIntegral ℤ y) :
    9 * y ∈ R2_int := by
  let K1 := IntermediateField.adjoin ℚ ({zeta3} : Set ℂ)
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩ := mem_K2_decomp y hy
  let y' : ℂ := y0 + y1 * (zeta3 * zeta9) + y2 * (zeta3 * zeta9) ^ 2
  let y'' : ℂ := y0 + y1 * (zeta3 ^ 2 * zeta9) + y2 * (zeta3 ^ 2 * zeta9) ^ 2
  have hy'_int : IsIntegral ℤ y' ∧ IsIntegral ℤ y'' := by
    obtain ⟨p, hpm, hp0⟩ := hy_int
    obtain ⟨A, B, C, hAK1, hBK1, hCK1, hspec⟩ := eval₂_add_mul_zeta9 y0 y1 y2 hy0 hy1 hy2 p
    have h0 := hspec 0
    simp only [Fin.val_zero, pow_zero, one_mul] at h0
    have hABC0 : A + B * zeta9 + C * zeta9 ^ 2 = 0 := h0.symm.trans hp0
    obtain ⟨hA0, hB0, hC0⟩ := K1_zeta9_linearIndependent A B C hAK1 hBK1 hCK1 hABC0
    refine ⟨⟨p, hpm, ?_⟩, ⟨p, hpm, ?_⟩⟩
    · have h1 := hspec 1
      simp only [Fin.val_one, pow_one] at h1
      rw [h1, hA0, hB0, hC0]; ring
    · have h2 := hspec 2
      simp only [Fin.val_two] at h2
      rw [h2, hA0, hB0, hC0]; ring
  have hz3_int : IsIntegral ℤ zeta3 := ⟨X ^ 2 + X + 1, by monicity!, by simpa using zeta3_sq_add⟩
  have hz9_int : IsIntegral ℤ zeta9 := ⟨X ^ 9 - 1, by monicity!, by simp [zeta9_pow_nine]⟩
  have h3y0_int : IsIntegral ℤ (3 * y0) := by
    have hsum : y0 + y1 * zeta9 + y2 * zeta9 ^ 2 + y' + y'' = 3 * y0 := by
      dsimp [y', y'']
      have hz4 : zeta3 ^ 4 = zeta3 := by linear_combination zeta3 * zeta3_cubed
      calc y0 + y1 * zeta9 + y2 * zeta9 ^ 2 +
            (y0 + y1 * (zeta3 * zeta9) + y2 * (zeta3 * zeta9) ^ 2) +
            (y0 + y1 * (zeta3 ^ 2 * zeta9) + y2 * (zeta3 ^ 2 * zeta9) ^ 2)
          = 3 * y0 + y1 * zeta9 * (1 + zeta3 + zeta3 ^ 2) +
            y2 * zeta9 ^ 2 * (1 + zeta3 ^ 2 + zeta3 ^ 4) := by ring
        _ = 3 * y0 := by
          rw [hz4]
          linear_combination y1 * zeta9 * zeta3_sq_add + y2 * zeta9 ^ 2 * zeta3_sq_add
    rw [← hsum]
    exact (hy_int.add hy'_int.1).add hy'_int.2
  have h3y1_int : IsIntegral ℤ (3 * y1) := by
    have hlin : y0 + y1 * zeta9 + y2 * zeta9 ^ 2 + zeta3 ^ 2 * y' + zeta3 * y'' = 3 * y1 * zeta9 := by
      dsimp [y', y'']
      linear_combination (y0 + y2 * zeta9 ^ 2) * zeta3_sq_add +
        (2 * y1 * zeta9 + y2 * zeta9 ^ 2 * (zeta3 + zeta3 ^ 2)) * zeta3_cubed
    have hsum : (y0 + y1 * zeta9 + y2 * zeta9 ^ 2 + zeta3 ^ 2 * y' + zeta3 * y'') *
        zeta9 ^ 8 = 3 * y1 := by
      rw [hlin]
      linear_combination 3 * y1 * zeta9_pow_nine
    rw [← hsum]
    exact ((hy_int.add ((hz3_int.pow 2).mul hy'_int.1)).add
      (hz3_int.mul hy'_int.2)).mul (hz9_int.pow 8)
  have h3y2_int : IsIntegral ℤ (3 * y2) := by
    have hlin : y0 + y1 * zeta9 + y2 * zeta9 ^ 2 + zeta3 * y' + zeta3 ^ 2 * y'' =
        3 * y2 * zeta9 ^ 2 := by
      dsimp [y', y'']
      linear_combination (y0 + y1 * zeta9) * zeta3_sq_add +
        (y1 * zeta9 * zeta3 + y2 * zeta9 ^ 2 * (2 + zeta3 ^ 3)) * zeta3_cubed
    have hsum : (y0 + y1 * zeta9 + y2 * zeta9 ^ 2 + zeta3 * y' + zeta3 ^ 2 * y'') *
        zeta9 ^ 7 = 3 * y2 := by
      rw [hlin]
      linear_combination 3 * y2 * zeta9_pow_nine
    rw [← hsum]
    exact ((hy_int.add (hz3_int.mul hy'_int.1)).add
      ((hz3_int.pow 2).mul hy'_int.2)).mul (hz9_int.pow 7)
  have hnine_K1 : ∀ w : ℂ, w ∈ K1 → IsIntegral ℤ (3 * w) → 9 * w ∈ R2_int := by
    intro w hwK1 hw3_int
    obtain ⟨u, v, rfl⟩ := mem_K1_basis w hwK1
    have h3w : 3 * ((u : ℂ) + v * zeta3) = ((3 * u : ℚ) : ℂ) + ((3 * v : ℚ) : ℂ) * zeta3 := by
      push_cast; ring
    rw [h3w] at hw3_int
    obtain ⟨a, b, ha, hb⟩ := three_mul_of_isIntegral_K1 hw3_int
    have ha9 : (9 : ℂ) * u = (a : ℂ) := by
      have : 9 * u = (a : ℚ) := by linarith
      exact_mod_cast this
    have hb9 : (9 : ℂ) * v = (b : ℂ) := by
      have : 9 * v = (b : ℚ) := by linarith
      exact_mod_cast this
    have h9w : 9 * ((u : ℂ) + v * zeta3) = (a : ℂ) + b * zeta9 ^ 3 := by
      rw [show zeta3 = zeta9 ^ 3 from rfl]
      linear_combination ha9 + zeta9 ^ 3 * hb9
    rw [h9w]
    exact R2_int.add_mem (intCast_mem R2_int a)
      (R2_int.mul_mem (intCast_mem R2_int b) (R2_int.pow_mem (Subring.subset_closure (by simp)) 3))
  have h9y0 := hnine_K1 y0 hy0 h3y0_int
  have h9y1 := hnine_K1 y1 hy1 h3y1_int
  have h9y2 := hnine_K1 y2 hy2 h3y2_int
  have hz9_R2 : zeta9 ∈ R2_int := Subring.subset_closure (by simp)
  have h9y : 9 * (y0 + y1 * zeta9 + y2 * zeta9 ^ 2) =
      (9 * y0) + (9 * y1) * zeta9 + (9 * y2) * zeta9 ^ 2 := by ring
  rw [h9y]
  exact R2_int.add_mem (R2_int.add_mem h9y0 (R2_int.mul_mem h9y1 hz9_R2))
    (R2_int.mul_mem h9y2 (R2_int.pow_mem hz9_R2 2))

private theorem R2_int_eq_span_int :
    ∀ x ∈ R2_int, ∃ c : Fin 6 → ℤ, x = evalZ ℂ zeta9 c := by
  intro x hx
  let M2 : Subring ℂ := {
    carrier := {x : ℂ | ∃ c : Fin 6 → ℤ, x = evalZ ℂ zeta9 c}
    zero_mem' := ⟨0, by simp [evalZ]⟩
    one_mem' := ⟨fun b => if b = 0 then 1 else 0, by
      simp only [evalZ, Fin.sum_univ_six, ↓reduceIte, Int.cast_one, Fin.val_zero, pow_zero,
        mul_one, Fin.reduceEq, Int.cast_zero, zero_mul, add_zero]⟩
    add_mem' := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (evalZ_add zeta9 c₁ c₂).symm⟩
    neg_mem' := by
      rintro _ ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      simp only [evalZ, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    mul_mem' := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨mulTablesZ c₁ c₂, (evalZ_mulTablesZ zeta9_minpoly_eval c₁ c₂).symm⟩
  }
  have hle : R2_int ≤ M2 := by
    rw [R2_int, Subring.closure_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun b => if b = 1 then 1 else 0, ?_⟩
    simp only [evalZ, Fin.sum_univ_six, Fin.reduceEq, ↓reduceIte, Int.cast_zero, zero_mul,
      Int.cast_one, Fin.val_one, pow_one, one_mul, zero_add, add_zero]
  exact hle hx

private lemma I_not_mem_K2 : I ∉ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ) := by
  intro hIK
  have hI_int_Z : IsIntegral ℤ I := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have h9I : 9 * I ∈ R2_int := nine_mul_mem_R2_int hIK hI_int_Z
  obtain ⟨c, hc⟩ := R2_int_eq_span_int (9 * I) h9I
  let neg81 : Fin 6 → ℤ := fun b => if b = 0 then -81 else 0
  have hsq : evalZ ℂ zeta9 (mulTablesZ c c) = evalZ ℂ zeta9 neg81 := by
    rw [evalZ_mulTablesZ zeta9_minpoly_eval c c, ← hc]
    have h81 : (9 * I) * (9 * I) = -81 := by
      calc (9 * I) * (9 * I) = 81 * I ^ 2 := by ring
        _ = -81 := by rw [I_sq]; ring
    rw [h81]
    simp [evalZ, neg81, Fin.sum_univ_six]
  have hceq := evalZ_C_unique hsq
  have hz19 : (4 : ZMod 19) ^ 6 + (4 : ZMod 19) ^ 3 + 1 = 0 := by decide
  have hmod19 : evalZ (ZMod 19) 4 (mulTablesZ c c) = evalZ (ZMod 19) 4 neg81 := by
    rw [hceq]
  rw [evalZ_mulTablesZ hz19 c c] at hmod19
  have h81_19 : evalZ (ZMod 19) 4 neg81 = (-81 : ZMod 19) := by
    simp [evalZ, neg81, Fin.sum_univ_six]
  rw [h81_19] at hmod19
  have hdec : ∀ x : ZMod 19, x * x ≠ (-81 : ZMod 19) := by decide
  exact hdec (evalZ (ZMod 19) 4 c) hmod19

/-! ### 12-dimensional `K0 = ℚ(i, ζ_9)` basis and `redMod` -/

def evalA (A : Type*) [CommRing A] (i z : A) (c : Fin 2 → Fin 6 → ℤ) : A :=
  ∑ a : Fin 2, ∑ b : Fin 6, (c a b : A) * i ^ (a : ℕ) * z ^ (b : ℕ)

lemma evalA_add {A : Type*} [CommRing A] (i z : A) (c₁ c₂ : Fin 2 → Fin 6 → ℤ) :
    evalA A i z (c₁ + c₂) = evalA A i z c₁ + evalA A i z c₂ := by
  simp only [evalA, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

lemma evalA_smul {A : Type*} [CommRing A] (i z : A) (k : ℤ) (c : Fin 2 → Fin 6 → ℤ) :
    evalA A i z (k • c) = (k : A) * evalA A i z c := by
  simp only [evalA, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, Finset.mul_sum]

def stepI (c : Fin 2 → Fin 6 → ℤ) : Fin 2 → Fin 6 → ℤ
  | 0, b => -c 1 b
  | 1, b => c 0 b

def stepZ (c : Fin 2 → Fin 6 → ℤ) (a : Fin 2) : Fin 6 → ℤ :=
  stepZ6 (c a)

lemma evalA_stepI {A : Type*} [CommRing A] {i z : A} (hi : i ^ 2 + 1 = 0)
    (c : Fin 2 → Fin 6 → ℤ) :
    evalA A i z (stepI c) = evalA A i z c * i := by
  simp only [evalA, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    stepI, Int.cast_neg]
  have hL : (∑ b : Fin 6, -(c 1 b : A) * z ^ (b : ℕ)) + ∑ b : Fin 6, (c 0 b : A) * i * z ^ (b : ℕ) =
      ∑ b : Fin 6, (-(c 1 b : A) * z ^ (b : ℕ) + (c 0 b : A) * i * z ^ (b : ℕ)) :=
    Finset.sum_add_distrib.symm
  have hR : ((∑ b : Fin 6, (c 0 b : A) * z ^ (b : ℕ)) + ∑ b : Fin 6, (c 1 b : A) * i * z ^ (b : ℕ)) * i =
      ∑ b : Fin 6, ((c 0 b : A) * z ^ (b : ℕ) * i + (c 1 b : A) * i * z ^ (b : ℕ) * i) := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun b _ => ?_
  linear_combination -(c 1 b : A) * z ^ (b : ℕ) * hi

lemma evalA_stepZ {A : Type*} [CommRing A] {i z : A} (hz : z ^ 6 + z ^ 3 + 1 = 0)
    (c : Fin 2 → Fin 6 → ℤ) :
    evalA A i z (stepZ c) = evalA A i z c * z := by
  simp only [evalA, stepZ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz1 : evalZ A z (stepZ6 (c a)) = evalZ A z (c a) * z := evalZ_stepZ6 hz (c a)
  have h1 : ∑ b : Fin 6, ((stepZ6 (c a) b : ℤ) : A) * i ^ (a : ℕ) * z ^ (b : ℕ) =
      i ^ (a : ℕ) * evalZ A z (stepZ6 (c a)) := by
    simp only [evalZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b : Fin 6, ((c a b : ℤ) : A) * i ^ (a : ℕ) * z ^ (b : ℕ) =
      i ^ (a : ℕ) * evalZ A z (c a) := by
    simp only [evalZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, hz1]; ring

def mulTables (c₁ c₂ : Fin 2 → Fin 6 → ℤ) : Fin 2 → Fin 6 → ℤ :=
  ∑ a : Fin 2, ∑ b : Fin 6, c₁ a b • (stepI^[a.1] (stepZ^[b.1] c₂))

lemma evalA_mulTables {A : Type*} [CommRing A] {i z : A}
    (hi : i ^ 2 + 1 = 0) (hz : z ^ 6 + z ^ 3 + 1 = 0) (c₁ c₂ : Fin 2 → Fin 6 → ℤ) :
    evalA A i z (mulTables c₁ c₂) = evalA A i z c₁ * evalA A i z c₂ := by
  have hiterZ (k : ℕ) : evalA A i z (stepZ^[k] c₂) = evalA A i z c₂ * z ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', evalA_stepZ hz, ih, pow_succ]; ring
  have hiterIZ (m k : ℕ) : evalA A i z (stepI^[m] (stepZ^[k] c₂)) =
      evalA A i z c₂ * i ^ m * z ^ k := by
    induction m with
    | zero => simp [hiterZ k]
    | succ m ih => rw [Function.iterate_succ_apply', evalA_stepI hi, ih, pow_succ]; ring
  have hsum_inner (a : Fin 2) (s : Finset (Fin 6)) :
      evalA A i z (∑ b ∈ s, c₁ a b • (stepI^[a.1] (stepZ^[b.1] c₂))) =
      ∑ b ∈ s, (c₁ a b : A) * evalA A i z (stepI^[a.1] (stepZ^[b.1] c₂)) := by
    induction s using Finset.induction_on with
    | empty => simp [evalA]
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs, evalA_add, evalA_smul, ih]
  have hsum_outer (s : Finset (Fin 2)) :
      evalA A i z (∑ a ∈ s, ∑ b : Fin 6, c₁ a b • (stepI^[a.1] (stepZ^[b.1] c₂))) =
      ∑ a ∈ s, evalA A i z (∑ b : Fin 6, c₁ a b • (stepI^[a.1] (stepZ^[b.1] c₂))) := by
    induction s using Finset.induction_on with
    | empty => simp [evalA]
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs, evalA_add, ih]
  unfold mulTables
  rw [hsum_outer Finset.univ]
  simp_rw [hsum_inner, hiterIZ]
  let E := evalA A i z c₂
  calc ∑ a : Fin 2, ∑ b : Fin 6, (c₁ a b : A) * (E * i ^ (a : ℕ) * z ^ (b : ℕ))
      = ∑ a : Fin 2, (∑ b : Fin 6, (c₁ a b : A) * i ^ (a : ℕ) * z ^ (b : ℕ)) * E := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = evalA A i z c₁ * E := (Finset.sum_mul _ _ E).symm

theorem rat_basis_linearIndependent :
    LinearIndependent ℚ (fun p : Fin 2 × Fin 6 => I ^ (p.1 : ℕ) * zeta9 ^ (p.2 : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  rw [Fintype.sum_prod_type] at hf
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    Algebra.smul_def, eq_ratCast] at hf
  let K2 := IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)
  have hz9_K2 : zeta9 ∈ K2 := subset_adjoin ℚ ({zeta9} : Set ℂ) (by simp)
  let u : ℂ := ∑ b : Fin 6, (f (0, b) : ℂ) * zeta9 ^ (b : ℕ)
  let v : ℂ := ∑ b : Fin 6, (f (1, b) : ℂ) * zeta9 ^ (b : ℕ)
  have huK2 : u ∈ K2 := sum_mem fun b _ =>
    K2.mul_mem (algebraMap ℚ K2 (f (0, b))).2 (K2.pow_mem hz9_K2 (b : ℕ))
  have hvK2 : v ∈ K2 := sum_mem fun b _ =>
    K2.mul_mem (algebraMap ℚ K2 (f (1, b))).2 (K2.pow_mem hz9_K2 (b : ℕ))
  have huv : u + v * I = 0 := by
    dsimp [u, v]
    have h1 : ∑ b : Fin 6, (f (1, b) : ℂ) * (I * zeta9 ^ (b : ℕ)) =
        (∑ b : Fin 6, (f (1, b) : ℂ) * zeta9 ^ (b : ℕ)) * I := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [← h1]
    exact hf
  have hv0 : v = 0 := by
    by_contra hvn
    have hIK2 : I ∈ K2 := by
      have hIeq : I = -u / v := by
        apply mul_right_cancel₀ hvn
        rw [div_mul_cancel₀ (-u) hvn]
        linear_combination huv
      rw [hIeq]
      exact K2.div_mem (K2.neg_mem huK2) hvK2
    exact I_not_mem_K2 hIK2
  have hu0 : u = 0 := by rw [hv0, zero_mul, add_zero] at huv; exact huv
  have hlin0 := Fintype.linearIndependent_iff.mp rat_basis_K2_linearIndependent
    (fun b => f (0, b)) (by simpa [Algebra.smul_def, u] using hu0)
  have hlin1 := Fintype.linearIndependent_iff.mp rat_basis_K2_linearIndependent
    (fun b => f (1, b)) (by simpa [Algebra.smul_def, v] using hv0)
  intro ⟨a, b⟩
  fin_cases a
  · exact hlin0 b
  · exact hlin1 b

theorem mem_K0_basis {x : ℂ} (hx : x ∈ K0) :
    ∃ c : Fin 2 → Fin 6 → ℚ,
      x = ∑ a : Fin 2, ∑ b : Fin 6, (c a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ) := by
  let Bset : Set ℂ := Set.range (fun p : Fin 2 × Fin 6 => I ^ (p.1 : ℕ) * zeta9 ^ (p.2 : ℕ))
  have hI0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  have hzeta9_pow_mem : ∀ n : ℕ, zeta9 ^ n ∈ Submodule.span ℚ Bset := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 6
      · exact Submodule.subset_span ⟨⟨0, ⟨n, hn⟩⟩, by simp⟩
      · have h6 : 6 ≤ n := le_of_not_gt hn
        have heq : zeta9 ^ n = -zeta9 ^ (n - 3) - zeta9 ^ (n - 6) := by
          have hpow : zeta9 ^ n = zeta9 ^ (n - 6) * zeta9 ^ 6 := by
            rw [← pow_add, Nat.sub_add_cancel h6]
          have hpow3 : zeta9 ^ (n - 3) = zeta9 ^ (n - 6) * zeta9 ^ 3 := by
            rw [← pow_add, show n - 6 + 3 = n - 3 by omega]
          rw [hpow, hpow3]
          linear_combination zeta9 ^ (n - 6) * zeta9_minpoly_eval
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.neg_mem _ (ih (n - 3) (by omega)))
          (ih (n - 6) (by omega))
  let S : Subalgebra ℚ ℂ := {
    carrier := Submodule.span ℚ Bset
    add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun q => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨(0, 0), by simp⟩)
    mul_mem' := by
      intro u v hu hv
      induction hu using Submodule.span_induction with
      | mem u0 hu0 =>
        induction hv using Submodule.span_induction with
        | mem v0 hv0 =>
          obtain ⟨⟨a1, b1⟩, rfl⟩ := hu0
          obtain ⟨⟨a2, b2⟩, rfl⟩ := hv0
          have hz_mem := hzeta9_pow_mem ((b1 : ℕ) + (b2 : ℕ))
          have hmul_eq : (I ^ (a1 : ℕ) * zeta9 ^ (b1 : ℕ)) * (I ^ (a2 : ℕ) * zeta9 ^ (b2 : ℕ)) =
              (I ^ ((a1 : ℕ) + (a2 : ℕ))) * zeta9 ^ ((b1 : ℕ) + (b2 : ℕ)) := by
            rw [pow_add, pow_add]; ring
          rw [hmul_eq]
          have ha_cases : (a1 : ℕ) + (a2 : ℕ) = 0 ∨ (a1 : ℕ) + (a2 : ℕ) = 1 ∨
              (a1 : ℕ) + (a2 : ℕ) = 2 := by omega
          rcases ha_cases with ha0 | ha1 | ha2
          · rw [ha0, pow_zero, one_mul]; exact hz_mem
          · rw [ha1, pow_one]
            have hI_mul : ∀ y ∈ Submodule.span ℚ Bset, I * y ∈ Submodule.span ℚ Bset := by
              intro y hy
              induction hy using Submodule.span_induction with
              | mem w hw =>
                obtain ⟨⟨a, b⟩, rfl⟩ := hw
                dsimp only
                fin_cases a
                · have h0 : I * (I ^ (0 : ℕ) * zeta9 ^ (b : ℕ)) =
                      I ^ ((1 : Fin 2) : ℕ) * zeta9 ^ (b : ℕ) := by
                    simp
                  rw [h0]
                  exact Submodule.subset_span ⟨((1 : Fin 2), b), rfl⟩
                · have hI : I * (I ^ (1 : ℕ) * zeta9 ^ (b : ℕ)) =
                      -(I ^ ((0 : Fin 2) : ℕ) * zeta9 ^ (b : ℕ)) := by
                    calc I * (I ^ (1 : ℕ) * zeta9 ^ (b : ℕ)) = I ^ 2 * zeta9 ^ (b : ℕ) := by
                          rw [pow_one]; ring
                      _ = -(I ^ ((0 : Fin 2) : ℕ) * zeta9 ^ (b : ℕ)) := by
                          rw [I_sq, Fin.val_zero, pow_zero, one_mul]; ring
                  rw [hI]
                  exact Submodule.neg_mem _ (Submodule.subset_span ⟨((0 : Fin 2), b), rfl⟩)
              | zero => simp
              | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
              | smul q _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ih
            exact hI_mul _ hz_mem
          · rw [ha2, I_sq, neg_one_mul]
            exact Submodule.neg_mem _ hz_mem
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul q _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ q ih
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
      | smul q _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ q ih
  }
  have hS_fin : Module.Finite ℚ S := by
    change Module.Finite ℚ (Submodule.span ℚ Bset)
    exact Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let F : IntermediateField ℚ ℂ := {
    S with
    inv_mem' := fun u huS => by
      by_cases hu0 : u = 0
      · subst hu0; simp
      · let mulu : S →ₗ[ℚ] S := LinearMap.mulLeft ℚ ⟨u, huS⟩
        have hinj : Function.Injective mulu := fun a b hab => by
          have : u * (a : ℂ) = u * (b : ℂ) := congrArg Subtype.val hab
          exact Subtype.ext (mul_left_cancel₀ hu0 this)
        obtain ⟨y, hy⟩ := mulu.surjective_of_injective hinj 1
        have hy_eq : u * (y : ℂ) = 1 := congrArg Subtype.val hy
        rw [inv_eq_of_mul_eq_one_right hy_eq]; exact y.2
  }
  have hK0F : K0 ≤ F := by
    rw [K0, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact Submodule.subset_span ⟨(1, 0), by simp⟩
    · exact Submodule.subset_span ⟨(0, 1), by simp⟩
  have hxS : x ∈ Submodule.span ℚ Bset := hK0F hx
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxS
  refine ⟨fun a b => c (a, b), ?_⟩
  have hs_sum : (c.sum fun i a => a • (I ^ (i.1 : ℕ) * zeta9 ^ (i.2 : ℕ))) =
      ∑ i : Fin 2 × Fin 6, c i • (I ^ (i.1 : ℕ) * zeta9 ^ (i.2 : ℕ)) :=
    Finsupp.sum_fintype c _ (fun _ => zero_smul ℚ _)
  rw [← hc, hs_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp [Algebra.smul_def, mul_assoc]

theorem rat_coords_unique {c₁ c₂ : Fin 2 → Fin 6 → ℚ}
    (h : (∑ a : Fin 2, ∑ b : Fin 6, (c₁ a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ)) =
         (∑ a : Fin 2, ∑ b : Fin 6, (c₂ a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ))) :
    c₁ = c₂ := by
  have h0 := Fintype.linearIndependent_iff.mp rat_basis_linearIndependent
    (fun p => c₁ p.1 p.2 - c₂ p.1 p.2) (by
      rw [Fintype.sum_prod_type]
      simp only [Algebra.smul_def, eq_ratCast]
      have hd : ∑ a : Fin 2, ∑ b : Fin 6, ((c₁ a b - c₂ a b : ℚ) : ℂ) *
          (I ^ (a : ℕ) * zeta9 ^ (b : ℕ)) = 0 := by
        push_cast
        simp only [sub_mul, Finset.sum_sub_distrib]
        have heq1 : (∑ a : Fin 2, ∑ b : Fin 6, (c₁ a b : ℂ) * (I ^ (a : ℕ) * zeta9 ^ (b : ℕ))) =
            ∑ a : Fin 2, ∑ b : Fin 6, (c₁ a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have heq2 : (∑ a : Fin 2, ∑ b : Fin 6, (c₂ a b : ℂ) * (I ^ (a : ℕ) * zeta9 ^ (b : ℕ))) =
            ∑ a : Fin 2, ∑ b : Fin 6, (c₂ a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [heq1, heq2, h, sub_self]
      exact hd)
  ext a b
  exact sub_eq_zero.mp (h0 (a, b))

theorem R_int_eq_span_int :
    ∀ x ∈ R_int, ∃ c : Fin 2 → Fin 6 → ℤ, x = evalA ℂ I zeta9 c := by
  intro x hx
  have hi0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  let M : Subring ℂ := {
    carrier := {x : ℂ | ∃ c : Fin 2 → Fin 6 → ℤ, x = evalA ℂ I zeta9 c}
    zero_mem' := ⟨0, by simp [evalA]⟩
    one_mem' := ⟨fun a b => if a = 0 ∧ b = 0 then 1 else 0, by
      simp [evalA, Fin.sum_univ_two, Fin.sum_univ_six]⟩
    add_mem' := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (evalA_add I zeta9 c₁ c₂).symm⟩
    neg_mem' := by
      rintro _ ⟨c, rfl⟩
      refine ⟨-c, ?_⟩
      simp [evalA]
    mul_mem' := by
      rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨mulTables c₁ c₂, (evalA_mulTables hi0 zeta9_minpoly_eval c₁ c₂).symm⟩
  }
  have hle : R_int ≤ M := by
    rw [R_int, Subring.closure_le]
    intro z hz
    rcases hz with rfl | rfl
    · refine ⟨fun a b => if a = 1 ∧ b = 0 then 1 else 0, ?_⟩
      simp [evalA, Fin.sum_univ_two, Fin.sum_univ_six]
    · refine ⟨fun a b => if a = 0 ∧ b = 1 then 1 else 0, ?_⟩
      simp [evalA, Fin.sum_univ_two, Fin.sum_univ_six]
  exact hle hx

theorem span_int_mem_R_int (c : Fin 2 → Fin 6 → ℤ) :
    evalA ℂ I zeta9 c ∈ R_int := by
  unfold evalA
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  exact R_int.mul_mem
    (R_int.mul_mem (intCast_mem R_int (c a b)) (R_int.pow_mem I_mem_R_int _))
    (R_int.pow_mem zeta9_mem_R_int _)

def intCoords (x : R_int) : Fin 2 → Fin 6 → ℤ :=
  (R_int_eq_span_int x.1 x.2).choose

lemma intCoords_spec (x : R_int) :
    (x : ℂ) = evalA ℂ I zeta9 (intCoords x) :=
  (R_int_eq_span_int x.1 x.2).choose_spec

lemma intCoords_eq_of (x : R_int) (c : Fin 2 → Fin 6 → ℤ)
    (hx : (x : ℂ) = evalA ℂ I zeta9 c) : intCoords x = c := by
  have hu := rat_coords_unique (c₁ := fun a b => (intCoords x a b : ℚ))
    (c₂ := fun a b => (c a b : ℚ))
    (by
      have h1 : (∑ a : Fin 2, ∑ b : Fin 6, ((intCoords x a b : ℚ) : ℂ) * I ^ (a : ℕ) *
          zeta9 ^ (b : ℕ)) = evalA ℂ I zeta9 (intCoords x) := by
        simp [evalA]
      have h2 : (∑ a : Fin 2, ∑ b : Fin 6, ((c a b : ℚ) : ℂ) * I ^ (a : ℕ) *
          zeta9 ^ (b : ℕ)) = evalA ℂ I zeta9 c := by
        simp [evalA]
      rw [h1, h2]
      exact (intCoords_spec x).symm.trans hx)
  ext a b
  exact_mod_cast congrFun (congrFun hu a) b

private lemma eval₂_add_mul_I_K2 (u v : ℂ)
    (hu : u ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ))
    (hv : v ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)) (p : ℤ[X]) :
    ∃ A B : ℂ, A ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ) ∧
      B ∈ IntermediateField.adjoin ℚ ({zeta9} : Set ℂ) ∧
      p.eval₂ (algebraMap ℤ ℂ) (u + v * I) = A + B * I ∧
      p.eval₂ (algebraMap ℤ ℂ) (u - v * I) = A - B * I := by
  let K2 := IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)
  have hI0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  have hpow : ∀ n : ℕ, ∃ A B : ℂ, A ∈ K2 ∧ B ∈ K2 ∧
      (u + v * I) ^ n = A + B * I ∧ (u - v * I) ^ n = A - B * I := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, K2.one_mem, K2.zero_mem, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A, B, hA, hB, hp, hm⟩ := ih
      refine ⟨A * u - B * v, A * v + B * u, K2.sub_mem (K2.mul_mem hA hu) (K2.mul_mem hB hv),
        K2.add_mem (K2.mul_mem hA hv) (K2.mul_mem hB hu), ?_, ?_⟩
      · rw [pow_succ, hp]
        linear_combination B * v * hI0
      · rw [pow_succ, hm]
        linear_combination B * v * hI0
  choose Afn Bfn hspec using hpow
  refine ⟨∑ n ∈ p.support, (p.coeff n : ℂ) * Afn n,
    ∑ n ∈ p.support, (p.coeff n : ℂ) * Bfn n, ?_, ?_, ?_, ?_⟩
  · exact sum_mem fun n _ => K2.mul_mem (intCast_mem K2 (p.coeff n)) (hspec n).1
  · exact sum_mem fun n _ => K2.mul_mem (intCast_mem K2 (p.coeff n)) (hspec n).2.1
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ e ∈ p.support, (algebraMap ℤ ℂ) (p.coeff e) * (u + v * I) ^ e
        = ∑ e ∈ p.support, (p.coeff e : ℂ) * (Afn e + Bfn e * I) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [eq_intCast, (hspec e).2.2.1]
      _ = (∑ e ∈ p.support, (p.coeff e : ℂ) * Afn e) +
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Bfn e) * I := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  · rw [eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ e ∈ p.support, (algebraMap ℤ ℂ) (p.coeff e) * (u - v * I) ^ e
        = ∑ e ∈ p.support, (p.coeff e : ℂ) * (Afn e - Bfn e * I) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [eq_intCast, (hspec e).2.2.2]
      _ = (∑ e ∈ p.support, (p.coeff e : ℂ) * Afn e) -
            (∑ e ∈ p.support, (p.coeff e : ℂ) * Bfn e) * I := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]

theorem eighteen_mul_mem_R_int {x : ℂ} (hx : x ∈ K0) (hx_int : IsIntegral ℤ x) :
    18 * x ∈ R_int := by
  obtain ⟨c, rfl⟩ := mem_K0_basis hx
  let K2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({zeta9} : Set ℂ)
  have hz9_K2 : zeta9 ∈ K2 := subset_adjoin ℚ ({zeta9} : Set ℂ) (by simp)
  let u : ℂ := ∑ b : Fin 6, (c 0 b : ℂ) * zeta9 ^ (b : ℕ)
  let v : ℂ := ∑ b : Fin 6, (c 1 b : ℂ) * zeta9 ^ (b : ℕ)
  have huK2 : u ∈ K2 := sum_mem fun b _ =>
    K2.mul_mem (algebraMap ℚ K2 (c 0 b)).2 (K2.pow_mem hz9_K2 (b : ℕ))
  have hvK2 : v ∈ K2 := sum_mem fun b _ =>
    K2.mul_mem (algebraMap ℚ K2 (c 1 b)).2 (K2.pow_mem hz9_K2 (b : ℕ))
  have hplus : (∑ a : Fin 2, ∑ b : Fin 6, (c a b : ℂ) * I ^ (a : ℕ) * zeta9 ^ (b : ℕ)) =
      u + v * I := by
    rw [Fin.sum_univ_two]
    dsimp [u, v]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hplus] at hx_int ⊢
  have hconj_int : IsIntegral ℤ (u - v * I) := by
    obtain ⟨p, hpm, hp0⟩ := hx_int
    obtain ⟨A, B, hAK2, hBK2, hAp, hAm⟩ := eval₂_add_mul_I_K2 u v huK2 hvK2 p
    have hAB0 : A + B * I = 0 := hAp.symm.trans hp0
    have hB0 : B = 0 := by
      by_contra hBn
      have hIK : I ∈ K2 := by
        have hIeq : I = -A / B := by
          apply mul_right_cancel₀ hBn
          rw [div_mul_cancel₀ (-A) hBn]
          linear_combination hAB0
        rw [hIeq]
        exact K2.div_mem (K2.neg_mem hAK2) hBK2
      exact I_not_mem_K2 hIK
    have hA0 : A = 0 := by rw [hB0, zero_mul, add_zero] at hAB0; exact hAB0
    refine ⟨p, hpm, ?_⟩
    rw [hAm, hA0, hB0]; ring
  have h_2u_int : IsIntegral ℤ (2 * u) := by
    have hsum : (u + v * I) + (u - v * I) = 2 * u := by ring
    rw [← hsum]; exact hx_int.add hconj_int
  have hI_int_Z : IsIntegral ℤ (-I) := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have h_2v_int : IsIntegral ℤ (2 * v) := by
    have hdiff : ((u + v * I) - (u - v * I)) * (-I) = 2 * v := by
      calc ((u + v * I) - (u - v * I)) * (-I) = -2 * v * I ^ 2 := by ring
        _ = 2 * v := by rw [I_sq]; ring
    rw [← hdiff]; exact (hx_int.sub hconj_int).mul hI_int_Z
  have h18u : 18 * u ∈ R_int := by
    rw [show (18 * u : ℂ) = 9 * (2 * u) by ring]
    exact R2_int_le_R_int (nine_mul_mem_R2_int (K2.mul_mem (algebraMap ℚ K2 2).2 huK2) h_2u_int)
  have h18v : 18 * v ∈ R_int := by
    rw [show (18 * v : ℂ) = 9 * (2 * v) by ring]
    exact R2_int_le_R_int (nine_mul_mem_R2_int (K2.mul_mem (algebraMap ℚ K2 2).2 hvK2) h_2v_int)
  rw [show 18 * (u + v * I) = 18 * u + (18 * v) * I by ring]
  exact R_int.add_mem h18u (R_int.mul_mem h18v I_mem_R_int)

/-- Reduction ring homomorphism `R_int →+* ZMod p` sending `I ↦ ip`, `zeta9 ↦ zp`. -/
def redMod (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) :
    R_int →+* ZMod p where
  toFun x := evalA (ZMod p) ip zp (intCoords x)
  map_one' := by
    let c1 : Fin 2 → Fin 6 → ℤ := fun a b => if a = 0 ∧ b = 0 then 1 else 0
    have hc1 : intCoords 1 = c1 := intCoords_eq_of 1 c1 (by
      change (1 : ℂ) = _
      simp [evalA, c1, Fin.sum_univ_two, Fin.sum_univ_six])
    rw [hc1]
    simp [evalA, c1, Fin.sum_univ_two, Fin.sum_univ_six]
  map_zero' := by
    have hc0 : intCoords 0 = 0 := intCoords_eq_of 0 0 (by
      change (0 : ℂ) = _
      simp [evalA])
    rw [hc0]
    simp [evalA]
  map_add' x y := by
    have hca : intCoords (x + y) = intCoords x + intCoords y := intCoords_eq_of (x + y) _ (by
      show (x : ℂ) + (y : ℂ) = _
      rw [intCoords_spec x, intCoords_spec y, evalA_add])
    rw [hca, evalA_add]
  map_mul' x y := by
    have hi0 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
    have hcm : intCoords (x * y) = mulTables (intCoords x) (intCoords y) :=
      intCoords_eq_of (x * y) _ (by
        show (x : ℂ) * (y : ℂ) = _
        rw [intCoords_spec x, intCoords_spec y, evalA_mulTables hi0 zeta9_minpoly_eval])
    rw [hcm, evalA_mulTables hi hz]

private lemma isIntegral_of_mem_R_int {x : ℂ} (hx : x ∈ R_int) : IsIntegral ℤ x := by
  have hI : IsIntegral ℤ I := ⟨X ^ 2 + 1, by monicity!, by simp [I_sq]⟩
  have hZ : IsIntegral ℤ zeta9 := ⟨X ^ 9 - 1, by monicity!, by simp [zeta9_pow_nine]⟩
  have hle : R_int ≤ (integralClosure ℤ ℂ).toSubring := by
    rw [R_int, Subring.closure_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hI
    · exact hZ
  exact hle hx

private lemma isIntegral_of_pow_three {x b : ℂ} (hb : b ∈ R_int) (h : x ^ 3 = b) :
    IsIntegral ℤ x :=
  IsIntegral.of_pow (by decide) (h ▸ isIntegral_of_mem_R_int hb)

private lemma redMod_zeta9 (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) :
    redMod p ip zp hi hz ⟨zeta9, zeta9_mem_R_int⟩ = zp := by
  let cz : Fin 2 → Fin 6 → ℤ := fun a b => if a = 0 ∧ b = 1 then 1 else 0
  have hcz : intCoords ⟨zeta9, zeta9_mem_R_int⟩ = cz := intCoords_eq_of _ cz (by
    change zeta9 = _
    simp [evalA, cz, Fin.sum_univ_two, Fin.sum_univ_six])
  change evalA (ZMod p) ip zp (intCoords ⟨zeta9, zeta9_mem_R_int⟩) = zp
  rw [hcz]
  simp [evalA, cz, Fin.sum_univ_two, Fin.sum_univ_six]

private lemma redMod_ofNat (p : ℕ) [NeZero p] (ip zp : ZMod p) (hi : ip ^ 2 + 1 = 0)
    (hz : zp ^ 6 + zp ^ 3 + 1 = 0) (n : ℕ) :
    redMod p ip zp hi hz ⟨(n : ℂ), natCast_mem R_int n⟩ = n := by
  let cn : Fin 2 → Fin 6 → ℤ := fun a b => if a = 0 ∧ b = 0 then (n : ℤ) else 0
  have hcn : intCoords ⟨(n : ℂ), natCast_mem R_int n⟩ = cn := intCoords_eq_of _ cn (by
    change (n : ℂ) = _
    simp [evalA, cn, Fin.sum_univ_two, Fin.sum_univ_six])
  change evalA (ZMod p) ip zp (intCoords ⟨(n : ℂ), natCast_mem R_int n⟩) = n
  rw [hcn]
  simp [evalA, cn, Fin.sum_univ_two, Fin.sum_univ_six]

private lemma mod37_zeta9 :
    (6 : ZMod 37) ^ 2 + 1 = 0 ∧ (7 : ZMod 37) ^ 6 + (7 : ZMod 37) ^ 3 + 1 = 0 := by
  decide

theorem not_cube_zeta9_K0 : ∀ c ∈ K0, c ^ 3 ≠ zeta9 := by
  intro c hc hcube
  have h18 : 18 * c ∈ R_int := eighteen_mul_mem_R_int hc (isIntegral_of_pow_three zeta9_mem_R_int hcube)
  let φ := redMod 37 6 7 mod37_zeta9.1 mod37_zeta9.2
  have hpow_R : (⟨18 * c, h18⟩ : R_int) ^ 3 =
      ⟨((5832 : ℕ) : ℂ), natCast_mem R_int 5832⟩ * ⟨zeta9, zeta9_mem_R_int⟩ := by
    ext; simp only [Subring.coe_pow, Subring.coe_mul]; push_cast; linear_combination 5832 * hcube
  have hmap := congrArg φ hpow_R
  rw [map_pow, map_mul, redMod_ofNat, redMod_zeta9] at hmap
  have hdec : ∀ x : ZMod 37, x ^ 3 ≠ (5832 : ZMod 37) * 7 := by decide
  exact hdec (φ ⟨18 * c, h18⟩) hmap

private lemma zmod541_lhs_pow180 (x : ZMod 541) (hx : x ≠ 0) (r : Fin 3) :
    (x ^ 3 * (15 : ZMod 541) ^ (r : ℕ)) ^ 180 = 1 := by
  have hfact : Fact (Nat.Prime 541) := ⟨by norm_num⟩
  rw [mul_pow, ← pow_mul, show 3 * 180 = 541 - 1 by decide,
    @ZMod.pow_card_sub_one_eq_one 541 hfact x hx, one_mul, ← pow_mul, mul_comm (r : ℕ) 180,
    pow_mul, mod541_noncube.2.2.1, one_pow]

private lemma zmod541_rhs_ne_zero :
    (0 : ZMod 541) ≠ (5832 : ZMod 541) * 2 := by
  decide

private lemma zmod541_18_ne_zero : (18 : ZMod 541) ≠ 0 := by decide

private lemma zmod541_5832 : (5832 : ZMod 541) = (18 : ZMod 541) ^ 3 := by decide

private lemma zmod541_rhs_pow180_ne_one :
    (1 : ZMod 541) ≠ ((5832 : ZMod 541) * 2) ^ 180 := by
  have hfact : Fact (Nat.Prime 541) := ⟨by norm_num⟩
  have h5832_pow : (5832 : ZMod 541) ^ 180 = 1 := by
    rw [zmod541_5832, ← pow_mul, show 3 * 180 = 541 - 1 by decide]
    exact @ZMod.pow_card_sub_one_eq_one 541 hfact 18 zmod541_18_ne_zero
  rw [mul_pow, h5832_pow, one_mul]
  exact mod541_noncube.2.2.2.symm

theorem not_cube_two_mul_K0 (r : Fin 3) :
    ∀ c ∈ K0, c ^ 3 * zeta9 ^ (r : ℕ) ≠ 2 := by
  intro c hc heq
  have hzr : zeta9 ^ (r : ℕ) * zeta9 ^ ((9 - (r : ℕ)) % 9) = 1 := by
    fin_cases r <;> simp
    · rw [show zeta9 * zeta9 ^ 8 = zeta9 ^ 9 by ring, zeta9_pow_nine]
    · rw [show zeta9 ^ 2 * zeta9 ^ 7 = zeta9 ^ 9 by ring, zeta9_pow_nine]
  have hmul : c ^ 3 = 2 * zeta9 ^ ((9 - (r : ℕ)) % 9) := by
    calc c ^ 3 = (c ^ 3 * zeta9 ^ (r : ℕ)) * zeta9 ^ ((9 - (r : ℕ)) % 9) := by
          rw [mul_assoc, hzr, mul_one]
      _ = 2 * zeta9 ^ ((9 - (r : ℕ)) % 9) := by rw [heq]
  have hb_R : 2 * zeta9 ^ ((9 - (r : ℕ)) % 9) ∈ R_int :=
    R_int.mul_mem (natCast_mem R_int 2) (R_int.pow_mem zeta9_mem_R_int _)
  have h18 : 18 * c ∈ R_int := eighteen_mul_mem_R_int hc (isIntegral_of_pow_three hb_R hmul)
  let φ := redMod 541 52 15 mod541_noncube.1 mod541_noncube.2.1
  have h_eq_R : (⟨18 * c, h18⟩ : R_int) ^ 3 * ⟨zeta9, zeta9_mem_R_int⟩ ^ (r : ℕ) =
      ⟨((5832 : ℕ) : ℂ), natCast_mem R_int 5832⟩ * ⟨((2 : ℕ) : ℂ), natCast_mem R_int 2⟩ := by
    ext; simp only [Subring.coe_mul, Subring.coe_pow]; push_cast; linear_combination 5832 * heq
  have hmap := congrArg φ h_eq_R
  rw [map_mul, map_pow, map_pow, map_mul, redMod_zeta9, redMod_ofNat, redMod_ofNat] at hmap
  let x := φ ⟨18 * c, h18⟩
  by_cases hx0 : x = 0
  · have hzero : (0 : ZMod 541) = (5832 : ZMod 541) * 2 := by simpa [x, hx0] using hmap
    exact zmod541_rhs_ne_zero hzero
  · have h180 := congrArg (· ^ 180) hmap
    change (x ^ 3 * (15 : ZMod 541) ^ (r : ℕ)) ^ 180 = ((5832 : ZMod 541) * 2) ^ 180 at h180
    rw [zmod541_lhs_pow180 x hx0 r] at h180
    exact zmod541_rhs_pow180_ne_one h180

private lemma zmod109_rhs_ne_zero (s : Fin 3) :
    (0 : ZMod 109) ≠ (5832 : ZMod 109) * 83 * (2 : ZMod 109) ^ (3 - (s : ℕ)) := by
  fin_cases s <;> decide

private lemma zmod109_rhs_pow36_ne_one (s : Fin 3) :
    (1 : ZMod 109) ≠ ((5832 : ZMod 109) * 83 * (2 : ZMod 109) ^ (3 - (s : ℕ))) ^ 36 := by
  rw [mul_pow, mul_pow, show (5832 : ZMod 109) ^ 36 = 1 by decide, one_mul,
    ← pow_mul, mul_comm (3 - (s : ℕ)) 36, pow_mul, mod109_noncube.2.2.2.2.1, one_pow, mul_one]
  exact mod109_noncube.2.2.2.2.2.2.2.symm

theorem not_cube_alphaY_mul_K0 (r s : Fin 3) :
    ∀ c ∈ K0, c ^ 3 * zeta9 ^ (r : ℕ) * 2 ^ (s : ℕ) ≠ alphaY := by
  intro c hc heq
  let c' := c * 2
  have hc'K0 : c' ∈ K0 := K0.mul_mem hc (IntermediateField.natCast_mem K0 2)
  have hzr : zeta9 ^ (r : ℕ) * zeta9 ^ ((9 - (r : ℕ)) % 9) = 1 := by
    fin_cases r <;> simp
    · rw [show zeta9 * zeta9 ^ 8 = zeta9 ^ 9 by ring, zeta9_pow_nine]
    · rw [show zeta9 ^ 2 * zeta9 ^ 7 = zeta9 ^ 9 by ring, zeta9_pow_nine]
  have hs3 : (s : ℕ) + (3 - (s : ℕ)) = 3 := by omega
  have hc'3 : c' ^ 3 = alphaY * zeta9 ^ ((9 - (r : ℕ)) % 9) * 2 ^ (3 - (s : ℕ)) := by
    calc c' ^ 3 = c ^ 3 * 2 ^ ((s : ℕ) + (3 - (s : ℕ))) := by dsimp [c']; rw [hs3]; ring
      _ = (c ^ 3 * 2 ^ (s : ℕ)) * 2 ^ (3 - (s : ℕ)) := by rw [pow_add]; ring
      _ = (c ^ 3 * zeta9 ^ (r : ℕ) * 2 ^ (s : ℕ)) * zeta9 ^ ((9 - (r : ℕ)) % 9) * 2 ^ (3 - (s : ℕ)) := by
          linear_combination -c ^ 3 * 2 ^ (s : ℕ) * 2 ^ (3 - (s : ℕ)) * hzr
      _ = alphaY * zeta9 ^ ((9 - (r : ℕ)) % 9) * 2 ^ (3 - (s : ℕ)) := by rw [heq]
  have hb_R : alphaY * zeta9 ^ ((9 - (r : ℕ)) % 9) * 2 ^ (3 - (s : ℕ)) ∈ R_int :=
    R_int.mul_mem (R_int.mul_mem alphaY_mem_R_int (R_int.pow_mem zeta9_mem_R_int _))
      (R_int.pow_mem (natCast_mem R_int 2) _)
  have h18 : 18 * c' ∈ R_int := eighteen_mul_mem_R_int hc'K0 (isIntegral_of_pow_three hb_R hc'3)
  let φ := redMod 109 76 66 mod109_noncube.1 mod109_noncube.2.1
  have h_eq_R : (⟨18 * c', h18⟩ : R_int) ^ 3 * ⟨zeta9, zeta9_mem_R_int⟩ ^ (r : ℕ) =
      ⟨((5832 : ℕ) : ℂ), natCast_mem R_int 5832⟩ * ⟨alphaY, alphaY_mem_R_int⟩ *
        ⟨((2 : ℕ) : ℂ), natCast_mem R_int 2⟩ ^ (3 - (s : ℕ)) := by
    ext
    simp only [Subring.coe_mul, Subring.coe_pow]
    push_cast
    have hpows : (2 : ℂ) ^ (s : ℕ) * (2 : ℂ) ^ (3 - (s : ℕ)) = (2 : ℂ) ^ 3 := by
      rw [← pow_add, hs3]
    calc (18 * (c * 2)) ^ 3 * zeta9 ^ (r : ℕ)
        = 5832 * (c ^ 3 * zeta9 ^ (r : ℕ) * 2 ^ 3) := by ring
      _ = 5832 * (c ^ 3 * zeta9 ^ (r : ℕ) * (2 ^ (s : ℕ) * 2 ^ (3 - (s : ℕ)))) := by
          rw [hpows]
      _ = 5832 * (c ^ 3 * zeta9 ^ (r : ℕ) * 2 ^ (s : ℕ)) * 2 ^ (3 - (s : ℕ)) := by ring
      _ = 5832 * alphaY * 2 ^ (3 - (s : ℕ)) := by rw [heq]
  have hmap := congrArg φ h_eq_R
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, redMod_zeta9, redMod_ofNat,
    redMod_ofNat] at hmap
  have hα_val : φ ⟨alphaY, alphaY_mem_R_int⟩ = (83 : ZMod 109) := by
    have hα_eq : (⟨alphaY, alphaY_mem_R_int⟩ : R_int) =
        ⟨zeta9, zeta9_mem_R_int⟩ - ⟨zeta9, zeta9_mem_R_int⟩ ^ 2 +
          ⟨zeta9, zeta9_mem_R_int⟩ ^ 3 - ⟨zeta9, zeta9_mem_R_int⟩ ^ 4 +
          ⟨zeta9, zeta9_mem_R_int⟩ ^ 5 := by
      ext; exact alphaY_eq_unit
    rw [hα_eq, map_add, map_sub, map_add, map_sub, map_pow, map_pow, map_pow, map_pow,
      redMod_zeta9]
    decide
  rw [hα_val] at hmap
  have hfact : Fact (Nat.Prime 109) := ⟨by decide⟩
  let x := φ ⟨18 * c', h18⟩
  by_cases hx0 : x = 0
  · have hzero : (0 : ZMod 109) = (5832 : ZMod 109) * 83 * (2 : ZMod 109) ^ (3 - (s : ℕ)) := by
      simpa [x, hx0] using hmap
    exact zmod109_rhs_ne_zero s hzero
  · have h36 := congrArg (· ^ 36) hmap
    have hlhs : (x ^ 3 * (66 : ZMod 109) ^ (r : ℕ)) ^ 36 = 1 := by
      rw [mul_pow, ← pow_mul, show 3 * 36 = 109 - 1 by decide,
        @ZMod.pow_card_sub_one_eq_one 109 hfact x hx0, one_mul, ← pow_mul, mul_comm (r : ℕ) 36,
        pow_mul, mod109_noncube.2.2.2.1, one_pow]
    change (x ^ 3 * (66 : ZMod 109) ^ (r : ℕ)) ^ 36 =
        ((5832 : ZMod 109) * 83 * (2 : ZMod 109) ^ (3 - (s : ℕ))) ^ 36 at h36
    rw [hlhs] at h36
    exact zmod109_rhs_pow36_ne_one s h36

/-! ## Two-stage Kummer tower and construction of `σ : Gal(ℂ/ℚ)` -/

private def adjoinTower (K₀ : IntermediateField ℚ ℂ) (α : ℕ → ℂ) : ℕ → IntermediateField ℚ ℂ
  | 0 => K₀
  | k + 1 => ((adjoinTower K₀ α k)⟮α (k + 1)⟯).restrictScalars ℚ

/-- `exists_gieseking_gal`: Galois automorphism fixing `K0`, `μ_{3^∞}`, and `2^{1/3^∞}`,
while moving every cube root of `alphaY`. -/
theorem exists_gieseking_gal :
    ∃ σ : Gal(ℂ/ℚ),
      (∀ x ∈ K0, σ x = x) ∧
      (∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → σ ζ = ζ) ∧
      (∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 2 → σ r = r) ∧
      (∀ w : ℂ, w ^ 3 = alphaY → σ w ≠ w) := by
  let α : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * I / ((3 ^ (k + 2) : ℕ) : ℂ))
  have hα0 : α 0 = zeta9 := rfl
  have hα_step : ∀ k, α (k + 1) ^ 3 = α k := by
    intro k
    dsimp [α]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    rw [pow_succ']
    have h3 : (3 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
    field_simp [h3]
  let F : ℕ → IntermediateField ℚ ℂ := adjoinTower K0 α
  have hF0 : F 0 = K0 := rfl
  have hF_step : ∀ k, F (k + 1) = ((F k)⟮α (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  have hno_α0 : ∀ c ∈ F 0, c ^ 3 ≠ α 0 := by rw [hF0, hα0]; exact not_cube_zeta9_K0
  have hζ_F0 : zeta3 ∈ F 0 := zeta3_mem_K0
  have hα0_F0 : α 0 ∈ F 0 := by rw [hF0, hα0]; exact zeta9_mem_K0
  obtain ⟨_, hdesc1⟩ := norm_cube_tower F α hζ_F0 hα0_F0
    (by rw [hα0]; intro h; have h9 := zeta9_pow_nine; rw [h] at h9; norm_num at h9)
    hno_α0 hα_step hF_step
  let Finf : IntermediateField ℚ ℂ := ⨆ k, F k
  have hF_le_Finf : ∀ k, F k ≤ Finf := fun k => le_iSup F k
  have hmonoF : Monotone F := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Finf : ∀ x ∈ Finf, ∃ k, x ∈ F k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoF.directed_le] at hx
    simpa using hx
  have h2_Finf : (2 : ℂ) ∈ Finf := hF_le_Finf 0 (IntermediateField.natCast_mem K0 2)
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hno_2 : ∀ c ∈ Finf, c ^ 3 ≠ 2 := by
    intro c hc hcube
    obtain ⟨k, hck⟩ := hmem_Finf c hc
    obtain ⟨r, d, hd0, hbd⟩ := hdesc1 k (IntermediateField.natCast_mem K0 2) h2_ne c hck hcube
    rw [hF0] at hd0
    rw [hα0] at hbd
    exact not_cube_two_mul_K0 r d hd0 hbd.symm
  have hex_root : ∀ a : ℂ, ∃ b : ℂ, b ^ 3 = a := fun a => by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 3 - C a : ℂ[X]) (by
      have : (X ^ 3 - C a : ℂ[X]).degree = 3 := by compute_degree!
      rw [this]; decide)
    exact ⟨b, by simpa [IsRoot.def, sub_eq_zero] using hb⟩
  let β : ℕ → ℂ := fun k => Nat.recOn k (2 : ℂ) (fun _ b => (hex_root b).choose)
  have hβ0 : β 0 = 2 := rfl
  have hβ_step : ∀ k, β (k + 1) ^ 3 = β k := fun k => (hex_root (β k)).choose_spec
  let G : ℕ → IntermediateField ℚ ℂ := adjoinTower Finf β
  have hG0 : G 0 = Finf := rfl
  have hG_step : ∀ k, G (k + 1) = ((G k)⟮β (k + 1)⟯).restrictScalars ℚ := fun _ => rfl
  obtain ⟨_, hdesc2⟩ := norm_cube_tower G β (hF_le_Finf 0 zeta3_mem_K0)
    h2_Finf h2_ne hno_2 hβ_step hG_step
  let Minf : IntermediateField ℚ ℂ := ⨆ k, G k
  have hG_le_Minf : ∀ k, G k ≤ Minf := fun k => le_iSup G k
  have hmonoG : Monotone G := by
    intro a b hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
          (fun x hx => mem_adjoin_simple_of_mem hx)
  have hmem_Minf : ∀ x ∈ Minf, ∃ k, x ∈ G k := by
    intro x hx
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmonoG.directed_le] at hx
    simpa using hx
  have hno_alphaY_Minf : ∀ w ∈ Minf, w ^ 3 ≠ alphaY := by
    intro w hw hcube
    obtain ⟨k, hwk⟩ := hmem_Minf w hw
    have hα_G0 : alphaY ∈ G 0 := hF_le_Finf 0 alphaY_mem_K0
    obtain ⟨s, c, hcFinf, hcs⟩ := hdesc2 k hα_G0 alphaY_ne_zero w hwk hcube
    rw [hG0] at hcFinf
    rw [hβ0] at hcs
    obtain ⟨m, hcm⟩ := hmem_Finf c hcFinf
    have hpow_ne : (2 : ℂ) ^ (s : ℕ) ≠ 0 := pow_ne_zero _ h2_ne
    have hbK0 : alphaY / 2 ^ (s : ℕ) ∈ F 0 := by
      rw [hF0]
      exact K0.div_mem alphaY_mem_K0 (K0.pow_mem (IntermediateField.natCast_mem K0 2) (s : ℕ))
    have hbne : alphaY / 2 ^ (s : ℕ) ≠ 0 := div_ne_zero alphaY_ne_zero hpow_ne
    have hc3 : c ^ 3 = alphaY / 2 ^ (s : ℕ) := by
      rw [eq_div_iff hpow_ne, ← hcs]
    obtain ⟨r, d, hd0, hbd⟩ := hdesc1 m hbK0 hbne c hcm hc3
    rw [hF0] at hd0
    rw [hα0] at hbd
    have hcontra : d ^ 3 * zeta9 ^ (r : ℕ) * 2 ^ (s : ℕ) = alphaY := by
      have hbd' := hbd.symm
      rw [eq_div_iff hpow_ne] at hbd'
      exact hbd'
    exact not_cube_alphaY_mul_K0 r s d hd0 hcontra
  have hζ_pow_mem : ∀ n : ℕ, ∀ ζ : ℂ, ζ ^ (3 ^ n) = 1 → ζ ∈ Finf := by
    intro n ζ hζn
    by_cases hn0 : n = 0
    · subst hn0; simp only [pow_zero, pow_one] at hζn; rw [hζn]; exact Finf.one_mem
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hζn' : ζ ^ (3 ^ (k + 2)) = 1 := by
        rw [pow_succ, pow_mul, hζn, one_pow]
      have hαk_mem : α k ∈ F k := by
        cases k with
        | zero => exact hα0 ▸ zeta9_mem_K0
        | succ m => exact IntermediateField.mem_adjoin_simple_self (F m) (α (m + 1))
      have hαk_pow : α k ^ (3 ^ (k + 2)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (k + 2) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      have hinj : Set.InjOn (fun m : ℕ => α k ^ m) (Finset.range (3 ^ (k + 2))) := by
        have hle_case : ∀ a b : ℕ, a < 3 ^ (k + 2) → b < 3 ^ (k + 2) → a ≤ b →
            α k ^ a = α k ^ b → a = b := by
          intro a b ha hb hle heq
          dsimp [α] at heq
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at heq
          obtain ⟨j, hj⟩ := heq
          have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hN : ((3 ^ (k + 2) : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (pow_pos (by decide : 0 < 3) (k + 2)).ne'
          have hratio : ((a : ℂ) - b) / ((3 ^ (k + 2) : ℕ) : ℂ) = j := by
            apply mul_right_cancel₀ h2piI
            linear_combination hj
          have hintC : ((a : ℤ) - b : ℂ) = ((j * (3 ^ (k + 2) : ℕ) : ℤ) : ℂ) := by
            calc ((a : ℤ) - b : ℂ) = (a : ℂ) - b := by push_cast; ring
              _ = (((a : ℂ) - b) / ((3 ^ (k + 2) : ℕ) : ℂ)) * ((3 ^ (k + 2) : ℕ) : ℂ) := by
                  rw [div_mul_cancel₀ _ hN]
              _ = ((j * (3 ^ (k + 2) : ℕ) : ℤ) : ℂ) := by rw [hratio]; push_cast; ring
          have hintZ : (a : ℤ) - b = j * (3 ^ (k + 2) : ℕ) := by exact_mod_cast hintC
          let N : ℤ := (3 ^ (k + 2) : ℕ)
          have h1 : (b : ℤ) - a = (3 ^ (k + 2) : ℕ) * (-j) := by linear_combination -hintZ
          have hdvd : N ∣ (b : ℤ) - a := ⟨-j, h1⟩
          have hlt : (b : ℤ) - a < N := by change (b : ℤ) - a < (3 ^ (k + 2) : ℕ); omega
          have hge : 0 ≤ (b : ℤ) - a := by omega
          have hzero : (b : ℤ) - a = 0 := by
            by_contra hnz
            have hpos : 0 < (b : ℤ) - a := lt_of_le_of_ne hge (Ne.symm hnz)
            exact absurd (Int.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
          omega
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
        rcases le_or_gt m₁ m₂ with hle | hlt
        · exact hle_case m₁ m₂ hm₁ hm₂ hle heq
        · exact (hle_case m₂ m₁ hm₂ hm₁ hlt.le heq.symm).symm
      let S : Finset ℂ := (Finset.range (3 ^ (k + 2))).image (fun m => α k ^ m)
      have hScard : S.card = 3 ^ (k + 2) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      let P : ℂ[X] := X ^ (3 ^ (k + 2)) - 1
      have hPne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (pow_pos (by decide) _) 1
      have hSub : S ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [P, eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm m _, pow_mul, hαk_pow, one_pow, sub_self]
      have hcard_le : P.roots.toFinset.card ≤ 3 ^ (k + 2) := by
        calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ 3 ^ (k + 2) := by dsimp [P]; compute_degree!
      have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hSub (by omega)
      have hζ_mem : ζ ∈ S := by
        rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hPne, IsRoot.def]
        simp [P, hζn']
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hζ_mem
      exact hF_le_Finf k ((F k).pow_mem hαk_mem m)
  have hr_pow_mem : ∀ n : ℕ, ∀ r : ℂ, r ^ (3 ^ n) = 2 → r ∈ Minf := by
    intro n r hrn
    have hβn_pow : β n ^ (3 ^ n) = 2 := by
      clear hrn
      induction n with
      | zero => simp [hβ0]
      | succ k ih => rw [pow_succ', pow_mul, hβ_step k, ih]
    have hβn_ne : β n ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero n (by decide))] at hβn_pow
      exact h2_ne hβn_pow.symm
    have hq_pow : (r / β n) ^ (3 ^ n) = 1 := by
      rw [div_pow, hrn, hβn_pow, div_self h2_ne]
    have hq_mem : r / β n ∈ Minf := hG_le_Minf 0 (hζ_pow_mem n _ hq_pow)
    have hβ_mem : β n ∈ Minf := by
      have hm : β n ∈ G n := by
        cases n with
        | zero => exact hβ0 ▸ (hG0 ▸ h2_Finf)
        | succ k => exact IntermediateField.mem_adjoin_simple_self (G k) (β (k + 1))
      exact hG_le_Minf n hm
    have heq : r = (r / β n) * β n := (div_mul_cancel₀ r hβn_ne).symm
    rw [heq]
    exact Minf.mul_mem hq_mem hβ_mem
  have hstep_qbar : ∀ {K : IntermediateField ℚ ℂ}, K ≤ qbar → ∀ {a : ℂ}, a ∈ qbar →
      (K⟮a⟯).restrictScalars ℚ ≤ qbar := by
    intro K hK a ha x hx
    let SK : Subalgebra K ℂ := {
      carrier := (qbar : Set ℂ)
      mul_mem' := qbar.mul_mem
      add_mem' := qbar.add_mem
      zero_mem' := qbar.zero_mem
      algebraMap_mem' := fun ⟨c, hc⟩ => hK hc
    }
    let qbarK : IntermediateField K ℂ := {
      SK with
      inv_mem' := fun _ hz => qbar.inv_mem hz
    }
    have hle : K⟮a⟯ ≤ qbarK :=
      IntermediateField.adjoin_le_iff.mpr (by intro z hz; subst hz; exact ha)
    exact hle hx
  have hFinf_qbar : Finf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact le_algebraicClosure ℚ ℂ K0
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hα_pow : α (m + 1) ^ (3 ^ (m + 3)) = 1 := by
        dsimp [α]; rw [← Complex.exp_nat_mul]
        have hnz : ((3 ^ (m + 3) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by decide : 0 < 3) _).ne'
        rw [mul_div_cancel₀ _ hnz, Complex.exp_two_pi_mul_I]
      exact IsIntegral.of_pow (pow_pos (by decide : 0 < 3) _) (by rw [hα_pow]; exact isIntegral_one)
  have hMinf_qbar : Minf ≤ qbar := by
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact hFinf_qbar
    | succ m ih =>
      refine hstep_qbar ih ?_
      have hm : β m ∈ qbar := ih (by
        cases m with
        | zero => exact hβ0 ▸ h2_Finf
        | succ j => exact IntermediateField.mem_adjoin_simple_self (G j) (β (j + 1)))
      have hβ3 : IsIntegral ℚ (β (m + 1) ^ 3) := by rw [hβ_step m]; exact hm
      exact IsIntegral.of_pow (by decide) hβ3
  let Mq : IntermediateField ℚ qbar := Minf.comap qbar.val
  have hK0_Minf : K0 ≤ Minf := hG_le_Minf 0 |>.trans' (hF_le_Finf 0)
  have hα_Minf : alphaY ∈ Minf := hK0_Minf alphaY_mem_K0
  have hζ_Minf : zeta3 ∈ Minf := hK0_Minf zeta3_mem_K0
  let αq : qbar := ⟨alphaY, hMinf_qbar hα_Minf⟩
  let ζq : qbar := ⟨zeta3, hMinf_qbar hζ_Minf⟩
  have hα_Mq : αq ∈ Mq := hα_Minf
  have hζ_Mq : ζq ∈ Mq := hζ_Minf
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root (X ^ 3 - C αq : qbar[X]) (by
    have : (X ^ 3 - C αq : qbar[X]).degree = 3 := by compute_degree!
    rw [this]; decide)
  have hw0_pow : w0 ^ 3 = αq := by
    simpa [IsRoot.def, sub_eq_zero] using hw0
  have hw0_C : (w0 : ℂ) ^ 3 = alphaY := congrArg Subtype.val hw0_pow
  have hno_Mq : ∀ c : Mq, c ^ 3 ≠ ⟨αq, hα_Mq⟩ := by
    intro ⟨c, hc⟩ heq
    exact hno_alphaY_Minf c.1 hc (congrArg (fun x : Mq => ((x : qbar) : ℂ)) heq)
  let fpoly : Mq[X] := X ^ 3 - C ⟨αq, hα_Mq⟩
  have hf_irr : Irreducible fpoly := irreducible_X_pow_three_sub hno_Mq
  have hmin : minpoly Mq w0 = fpoly := (minpoly.eq_of_irreducible_of_monic hf_irr
    (by simp [fpoly, hw0_pow]) (monic_X_pow_sub_C _ (by decide))).symm
  have hw0_int : IsIntegral Mq w0 := ⟨fpoly, monic_X_pow_sub_C _ (by decide), by simp [fpoly, hw0_pow]⟩
  let pb := IntermediateField.adjoin.powerBasis hw0_int
  let ζM : Mq⟮w0⟯ := algebraMap Mq Mq⟮w0⟯ ⟨ζq, hζ_Mq⟩
  have hζw0 : aeval (ζM * pb.gen) (minpoly Mq (pb.gen : Mq⟮w0⟯)) = 0 := by
    have hmin_pb : minpoly Mq (pb.gen : Mq⟮w0⟯) = fpoly := by
      refine (minpoly.eq_of_irreducible_of_monic hf_irr (Subtype.ext ?_)
        (monic_X_pow_sub_C _ (by decide))).symm
      simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C, Subalgebra.coe_zero]
      change (pb.gen : qbar) ^ 3 - αq = 0
      rw [show (pb.gen : qbar) = w0 from rfl, hw0_pow, sub_self]
    rw [hmin_pb]
    apply Subtype.ext
    simp only [fpoly, map_sub, map_pow, aeval_X, aeval_C]
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext zeta3_cubed
    change (ζq * w0) ^ 3 - αq = 0
    rw [mul_pow, hζ3q, one_mul, hw0_pow, sub_self]
  let τ0 : Mq⟮w0⟯ →ₐ[Mq] Mq⟮w0⟯ := pb.lift (ζM * pb.gen) hζw0
  have hτ0_cube : τ0.comp (τ0.comp τ0) = AlgHom.id Mq Mq⟮w0⟯ := by
    apply pb.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
    have hgen : τ0 pb.gen = ζM * pb.gen := pb.lift_gen _ _
    rw [hgen, map_mul, hgen, AlgHom.commutes, map_mul, map_mul, hgen, AlgHom.commutes]
    apply Subtype.ext
    have hζ3q : ζq ^ 3 = 1 := Subtype.ext zeta3_cubed
    change ζq * (ζq * (ζq * w0)) = w0
    calc ζq * (ζq * (ζq * w0)) = ζq ^ 3 * w0 := by ring
      _ = w0 := by rw [hζ3q, one_mul]
  let e0 : Mq⟮w0⟯ ≃ₐ[Mq] Mq⟮w0⟯ := {
    τ0 with
    invFun := τ0.comp τ0
    left_inv := fun x => DFunLike.congr_fun hτ0_cube x
    right_inv := fun x => by
      change τ0 (τ0 (τ0 x)) = x
      exact DFunLike.congr_fun hτ0_cube x
  }
  have : Algebra.IsAlgebraic Mq qbar := by
    have : Algebra.IsAlgebraic ℚ qbar := inferInstance
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) (L := Mq) (A := qbar)
  have : Normal Mq qbar := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let τq : qbar ≃ₐ[Mq] qbar := e0.liftNormal qbar
  let τGQ : GQ := τq.restrictScalars ℚ
  obtain ⟨σ, hσ_res⟩ := galRes_surjective τGQ
  have hσ_fix_Minf : ∀ x ∈ Minf, σ x = x := by
    intro x hx
    have hxq : x ∈ qbar := hMinf_qbar hx
    have hxMq : (⟨x, hxq⟩ : qbar) ∈ Mq := hx
    have h1 := congrArg (fun g : GQ => (g ⟨x, hxq⟩ : ℂ)) hσ_res
    rw [coe_galRes] at h1
    change σ x = ((τq (algebraMap Mq qbar ⟨⟨x, hxq⟩, hxMq⟩) : qbar) : ℂ) at h1
    rw [τq.commutes] at h1
    exact h1
  refine ⟨σ, fun x hx => hσ_fix_Minf x (hK0_Minf hx),
    fun n ζ hζn => hσ_fix_Minf ζ (hG_le_Minf 0 (hζ_pow_mem n ζ hζn)),
    fun n r hrn => hσ_fix_Minf r (hr_pow_mem n r hrn), ?_⟩
  intro w hw hsw
  obtain ⟨r, hr⟩ := eq_zeta3_pow_of_pow_three_eq (hw.trans hw0_C.symm)
  have hw0_σ : σ (w0 : ℂ) = zeta3 * (w0 : ℂ) := by
    have h1 := congrArg (fun g : GQ => (g w0 : ℂ)) hσ_res
    rw [coe_galRes] at h1
    have h2 : τGQ w0 = (τq (algebraMap Mq⟮w0⟯ qbar ⟨w0, IntermediateField.mem_adjoin_simple_self Mq w0⟩)) := rfl
    rw [h1, h2, e0.liftNormal_commutes]
    have hgen : e0 ⟨w0, IntermediateField.mem_adjoin_simple_self Mq w0⟩ =
        ζM * pb.gen := pb.lift_gen _ hζw0
    simp [hgen, ζM, pb, ζq]
  have hw_ne0 : (w0 : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hw0_C; simp at hw0_C; exact alphaY_ne_zero hw0_C.symm
  have hζr_fix : σ (zeta3 ^ (r : ℕ)) = zeta3 ^ (r : ℕ) := by
    rw [map_pow, hσ_fix_Minf zeta3 hζ_Minf]
  have hsw_val : σ w = zeta3 * w := by
    rw [hr, map_mul, hζr_fix, hw0_σ]; ring
  rw [hsw_val] at hsw
  have hzeta1 : zeta3 = 1 := by
    have hw_ne : w ≠ 0 := by
      rw [hr]
      exact mul_ne_zero (pow_ne_zero _ (by
        intro h; have h3 := zeta3_cubed; rw [h] at h3; norm_num at h3)) hw_ne0
    apply mul_right_cancel₀ hw_ne
    simpa [one_mul] using hsw
  exact zeta3_ne_one hzeta1

end OAI.NumberTheory.Transcendence.Gieseking
