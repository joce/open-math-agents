import OMAReductions.R_mo_514640_R1
import Mathlib

/-!
# Metric dimension of the Hamming graph H(4,6)

Source: https://mathoverflow.net/questions/514640 (CC BY-SA 4.0).
Credit: @joce

The vertices are the length-four words on six symbols. The graph joins words
that differ in one coordinate, so its graph distance is the Hamming distance:
each step changes one coordinate, and the differing coordinates can be changed
one at a time. A resolving set distinguishes every pair of vertices by their
distances to its elements. The proposed value is ten.
-/

namespace HammingCertificate

open OMA.S_mo_514640

def queries : Fin 10 → Word :=
  ![![4,4,4,2], ![0,3,1,2], ![2,3,4,5], ![2,5,5,0], ![1,5,0,3],
    ![3,2,0,4], ![3,0,2,3], ![0,1,5,5], ![1,2,2,1], ![1,0,1,4]]

def word (i : Fin 1296) : Word :=
  ![Fin.ofNat 6 (i.val / 216), Fin.ofNat 6 (i.val / 36),
    Fin.ofNat 6 (i.val / 6), Fin.ofNat 6 i.val]

lemma word_surjective : Function.Surjective word := by
  intro f
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  let n := 216 * (f 0).val + 36 * (f 1).val + 6 * (f 2).val + (f 3).val
  refine ⟨⟨n, by dsimp [n]; omega⟩, ?_⟩
  funext i
  fin_cases i
  all_goals
    apply Fin.ext
    simp [word, n, Fin.ofNat]
    omega


def dist (x y : Word) : ℕ :=
  (List.ofFn (fun i : Fin 4 => if x i ≠ y i then (1 : ℕ) else 0)).sum

lemma dist_eq (x y : Word) : dist x y = hammingDist x y := by
  rw [hammingDist, Finset.card_filter]
  simp [dist, Fin.sum_univ_four, Nat.add_assoc]

def key (w : Word) : ℕ :=
  (List.ofFn (fun i : Fin 10 => dist w (queries i) * 5 ^ i.val)).sum


def keyBlock (start count : ℕ) : List ℕ :=
  (List.range' start count).map (fun i => key (word (Fin.ofNat 1296 i)))

private theorem keyBlock_append (start count more : ℕ) :
    keyBlock start count ++ keyBlock (start + count) more = keyBlock start (count + more) := by
  unfold keyBlock
  rw [← List.map_append]
  congr 1
  simpa only [one_mul] using (List.range'_append (s := start) (m := count)
    (n := more) (step := 1))

private theorem joinKeys {start count more : ℕ} {xs ys : List ℕ}
    (h₁ : keyBlock start count = xs) (h₂ : keyBlock (start + count) more = ys) :
    keyBlock start (count + more) = xs ++ ys := by
  rw [← keyBlock_append, h₁, h₂]

private def keys0 : List ℕ := [7714869, 7324369, 7714988, 7698744, 5758744, 7636844, 5765489, 5374989, 5765608, 5749364, 3809364, 5687464, 7312369, 6921869, 7312488, 7296244, 5356244, 7234344, 7718619, 7328119, 7718738, 7702494, 5762494, 7640594, 7718593, 7328093, 7718712, 7702468, 5762468, 7640568, 7640369, 7249869, 7640488, 7624244, 5684244, 7562344]

private theorem keys0_correct : keyBlock 0 36 = keys0 := by decide +kernel

private def keys1 : List ℕ := [9605494, 9214994, 9605613, 9589369, 7649369, 9527469, 7656114, 7265614, 7656233, 7639989, 5699989, 7578089, 9202994, 8812494, 9203113, 9186869, 7246869, 9124969, 9609244, 9218744, 9609363, 9593119, 7653119, 9531219, 9609218, 9218718, 9609337, 9593093, 7653093, 9531193, 9530994, 9140494, 9531113, 9514869, 7574869, 9452969]

private theorem keys1_correct : keyBlock 36 36 = keys1 := by decide +kernel

private def keys2 : List ℕ := [9289869, 8899369, 9289988, 9273744, 7333744, 9211844, 7340489, 6949989, 7340608, 7324364, 5384364, 7262464, 8887369, 8496869, 8887488, 8871244, 6931244, 8809344, 9293619, 8903119, 9293738, 9277494, 7337494, 9215594, 9293593, 8903093, 9293712, 9277468, 7337468, 9215568, 9215369, 8824869, 9215488, 9199244, 7259244, 9137344]

private theorem keys2_correct : keyBlock 72 36 = keys2 := by decide +kernel

private def keys3 : List ℕ := [9683589, 9293089, 9683708, 9667464, 7727464, 9605564, 7734209, 7343709, 7734328, 7718084, 5778084, 7656184, 9281089, 8890589, 9281208, 9264964, 7324964, 9203064, 9687339, 9296839, 9687458, 9671214, 7731214, 9609314, 9687313, 9296813, 9687432, 9671188, 7731188, 9609288, 9609089, 9218589, 9609208, 9592964, 7652964, 9531064]

private theorem keys3_correct : keyBlock 108 36 = keys3 := by decide +kernel

private def keys4 : List ℕ := [9683618, 9293118, 9683737, 9667493, 7727493, 9605593, 7734238, 7343738, 7734357, 7718113, 5778113, 7656213, 9281118, 8890618, 9281237, 9264993, 7324993, 9203093, 9687368, 9296868, 9687487, 9671243, 7731243, 9609343, 9687342, 9296842, 9687461, 9671217, 7731217, 9609317, 9609118, 9218618, 9609237, 9592993, 7652993, 9531093]

private theorem keys4_correct : keyBlock 144 36 = keys4 := by decide +kernel

private def keys5 : List ℕ := [9682869, 9292369, 9682988, 9666744, 7726744, 9604844, 7733489, 7342989, 7733608, 7717364, 5777364, 7655464, 9280369, 8889869, 9280488, 9264244, 7324244, 9202344, 9686619, 9296119, 9686738, 9670494, 7730494, 9608594, 9686593, 9296093, 9686712, 9670468, 7730468, 9608568, 9608369, 9217869, 9608488, 9592244, 7652244, 9530344]

private theorem keys5_correct : keyBlock 180 36 = keys5 := by decide +kernel

private def keys6 : List ℕ := [5448624, 5058124, 5448743, 5432499, 3492499, 5370599, 3499244, 3108744, 3499363, 3483119, 1543119, 3421219, 5046124, 4655624, 5046243, 5029999, 3089999, 4968099, 5452374, 5061874, 5452493, 5436249, 3496249, 5374349, 5452348, 5061848, 5452467, 5436223, 3496223, 5374323, 5374124, 4983624, 5374243, 5357999, 3417999, 5296099]

private theorem keys6_correct : keyBlock 216 36 = keys6 := by decide +kernel

private def keys7 : List ℕ := [7339249, 6948749, 7339368, 7323124, 5383124, 7261224, 5389869, 4999369, 5389988, 5373744, 3433744, 5311844, 6936749, 6546249, 6936868, 6920624, 4980624, 6858724, 7342999, 6952499, 7343118, 7326874, 5386874, 7264974, 7342973, 6952473, 7343092, 7326848, 5386848, 7264948, 7264749, 6874249, 7264868, 7248624, 5308624, 7186724]

private theorem keys7_correct : keyBlock 252 36 = keys7 := by decide +kernel

private def keys8 : List ℕ := [7023624, 6633124, 7023743, 7007499, 5067499, 6945599, 5074244, 4683744, 5074363, 5058119, 3118119, 4996219, 6621124, 6230624, 6621243, 6604999, 4664999, 6543099, 7027374, 6636874, 7027493, 7011249, 5071249, 6949349, 7027348, 6636848, 7027467, 7011223, 5071223, 6949323, 6949124, 6558624, 6949243, 6932999, 4992999, 6871099]

private theorem keys8_correct : keyBlock 288 36 = keys8 := by decide +kernel

private def keys9 : List ℕ := [7417344, 7026844, 7417463, 7401219, 5461219, 7339319, 5467964, 5077464, 5468083, 5451839, 3511839, 5389939, 7014844, 6624344, 7014963, 6998719, 5058719, 6936819, 7421094, 7030594, 7421213, 7404969, 5464969, 7343069, 7421068, 7030568, 7421187, 7404943, 5464943, 7343043, 7342844, 6952344, 7342963, 7326719, 5386719, 7264819]

private theorem keys9_correct : keyBlock 324 36 = keys9 := by decide +kernel

private def keys10 : List ℕ := [7417373, 7026873, 7417492, 7401248, 5461248, 7339348, 5467993, 5077493, 5468112, 5451868, 3511868, 5389968, 7014873, 6624373, 7014992, 6998748, 5058748, 6936848, 7421123, 7030623, 7421242, 7404998, 5464998, 7343098, 7421097, 7030597, 7421216, 7404972, 5464972, 7343072, 7342873, 6952373, 7342992, 7326748, 5386748, 7264848]

private theorem keys10_correct : keyBlock 360 36 = keys10 := by decide +kernel

private def keys11 : List ℕ := [7416624, 7026124, 7416743, 7400499, 5460499, 7338599, 5467244, 5076744, 5467363, 5451119, 3511119, 5389219, 7014124, 6623624, 7014243, 6997999, 5057999, 6936099, 7420374, 7029874, 7420493, 7404249, 5464249, 7342349, 7420348, 7029848, 7420467, 7404223, 5464223, 7342323, 7342124, 6951624, 7342243, 7325999, 5385999, 7264099]

private theorem keys11_correct : keyBlock 396 36 = keys11 := by decide +kernel

private def keys12 : List ℕ := [7792849, 7402349, 7792968, 7776724, 5836724, 7714824, 5843469, 5452969, 5843588, 5827344, 3887344, 5765444, 7390349, 6999849, 7390468, 7374224, 5434224, 7312324, 7796599, 7406099, 7796718, 7780474, 5840474, 7718574, 7796573, 7406073, 7796692, 7780448, 5840448, 7718548, 7718349, 7327849, 7718468, 7702224, 5762224, 7640324]

private theorem keys12_correct : keyBlock 432 36 = keys12 := by decide +kernel

private def keys13 : List ℕ := [9683474, 9292974, 9683593, 9667349, 7727349, 9605449, 7734094, 7343594, 7734213, 7717969, 5777969, 7656069, 9280974, 8890474, 9281093, 9264849, 7324849, 9202949, 9687224, 9296724, 9687343, 9671099, 7731099, 9609199, 9687198, 9296698, 9687317, 9671073, 7731073, 9609173, 9608974, 9218474, 9609093, 9592849, 7652849, 9530949]

private theorem keys13_correct : keyBlock 468 36 = keys13 := by decide +kernel

private def keys14 : List ℕ := [9367849, 8977349, 9367968, 9351724, 7411724, 9289824, 7418469, 7027969, 7418588, 7402344, 5462344, 7340444, 8965349, 8574849, 8965468, 8949224, 7009224, 8887324, 9371599, 8981099, 9371718, 9355474, 7415474, 9293574, 9371573, 8981073, 9371692, 9355448, 7415448, 9293548, 9293349, 8902849, 9293468, 9277224, 7337224, 9215324]

private theorem keys14_correct : keyBlock 504 36 = keys14 := by decide +kernel

private def keys15 : List ℕ := [9761569, 9371069, 9761688, 9745444, 7805444, 9683544, 7812189, 7421689, 7812308, 7796064, 5856064, 7734164, 9359069, 8968569, 9359188, 9342944, 7402944, 9281044, 9765319, 9374819, 9765438, 9749194, 7809194, 9687294, 9765293, 9374793, 9765412, 9749168, 7809168, 9687268, 9687069, 9296569, 9687188, 9670944, 7730944, 9609044]

private theorem keys15_correct : keyBlock 540 36 = keys15 := by decide +kernel

private def keys16 : List ℕ := [9761598, 9371098, 9761717, 9745473, 7805473, 9683573, 7812218, 7421718, 7812337, 7796093, 5856093, 7734193, 9359098, 8968598, 9359217, 9342973, 7402973, 9281073, 9765348, 9374848, 9765467, 9749223, 7809223, 9687323, 9765322, 9374822, 9765441, 9749197, 7809197, 9687297, 9687098, 9296598, 9687217, 9670973, 7730973, 9609073]

private theorem keys16_correct : keyBlock 576 36 = keys16 := by decide +kernel

private def keys17 : List ℕ := [9760849, 9370349, 9760968, 9744724, 7804724, 9682824, 7811469, 7420969, 7811588, 7795344, 5855344, 7733444, 9358349, 8967849, 9358468, 9342224, 7402224, 9280324, 9764599, 9374099, 9764718, 9748474, 7808474, 9686574, 9764573, 9374073, 9764692, 9748448, 7808448, 9686548, 9686349, 9295849, 9686468, 9670224, 7730224, 9608324]

private theorem keys17_correct : keyBlock 612 36 = keys17 := by decide +kernel

private def keys18 : List ℕ := [7774249, 7383749, 7774368, 7758124, 5818124, 7696224, 5824869, 5434369, 5824988, 5808744, 3868744, 5746844, 7371749, 6981249, 7371868, 7355624, 5415624, 7293724, 7777999, 7387499, 7778118, 7761874, 5821874, 7699974, 7777973, 7387473, 7778092, 7761848, 5821848, 7699948, 7699749, 7309249, 7699868, 7683624, 5743624, 7621724]

private theorem keys18_correct : keyBlock 648 36 = keys18 := by decide +kernel

private def keys19 : List ℕ := [9664874, 9274374, 9664993, 9648749, 7708749, 9586849, 7715494, 7324994, 7715613, 7699369, 5759369, 7637469, 9262374, 8871874, 9262493, 9246249, 7306249, 9184349, 9668624, 9278124, 9668743, 9652499, 7712499, 9590599, 9668598, 9278098, 9668717, 9652473, 7712473, 9590573, 9590374, 9199874, 9590493, 9574249, 7634249, 9512349]

private theorem keys19_correct : keyBlock 684 36 = keys19 := by decide +kernel

private def keys20 : List ℕ := [9349249, 8958749, 9349368, 9333124, 7393124, 9271224, 7399869, 7009369, 7399988, 7383744, 5443744, 7321844, 8946749, 8556249, 8946868, 8930624, 6990624, 8868724, 9352999, 8962499, 9353118, 9336874, 7396874, 9274974, 9352973, 8962473, 9353092, 9336848, 7396848, 9274948, 9274749, 8884249, 9274868, 9258624, 7318624, 9196724]

private theorem keys20_correct : keyBlock 720 36 = keys20 := by decide +kernel

private def keys21 : List ℕ := [9742969, 9352469, 9743088, 9726844, 7786844, 9664944, 7793589, 7403089, 7793708, 7777464, 5837464, 7715564, 9340469, 8949969, 9340588, 9324344, 7384344, 9262444, 9746719, 9356219, 9746838, 9730594, 7790594, 9668694, 9746693, 9356193, 9746812, 9730568, 7790568, 9668668, 9668469, 9277969, 9668588, 9652344, 7712344, 9590444]

private theorem keys21_correct : keyBlock 756 36 = keys21 := by decide +kernel

private def keys22 : List ℕ := [9742998, 9352498, 9743117, 9726873, 7786873, 9664973, 7793618, 7403118, 7793737, 7777493, 5837493, 7715593, 9340498, 8949998, 9340617, 9324373, 7384373, 9262473, 9746748, 9356248, 9746867, 9730623, 7790623, 9668723, 9746722, 9356222, 9746841, 9730597, 7790597, 9668697, 9668498, 9277998, 9668617, 9652373, 7712373, 9590473]

private theorem keys22_correct : keyBlock 792 36 = keys22 := by decide +kernel

private def keys23 : List ℕ := [9742249, 9351749, 9742368, 9726124, 7786124, 9664224, 7792869, 7402369, 7792988, 7776744, 5836744, 7714844, 9339749, 8949249, 9339868, 9323624, 7383624, 9261724, 9745999, 9355499, 9746118, 9729874, 7789874, 9667974, 9745973, 9355473, 9746092, 9729848, 7789848, 9667948, 9667749, 9277249, 9667868, 9651624, 7711624, 9589724]

private theorem keys23_correct : keyBlock 828 36 = keys23 := by decide +kernel

private def keys24 : List ℕ := [7792998, 7402498, 7793117, 7776873, 5836873, 7714973, 5843618, 5453118, 5843737, 5827493, 3887493, 5765593, 7390498, 6999998, 7390617, 7374373, 5434373, 7312473, 7796748, 7406248, 7796867, 7780623, 5840623, 7718723, 7796722, 7406222, 7796841, 7780597, 5840597, 7718697, 7718498, 7327998, 7718617, 7702373, 5762373, 7640473]

private theorem keys24_correct : keyBlock 864 36 = keys24 := by decide +kernel

private def keys25 : List ℕ := [9683623, 9293123, 9683742, 9667498, 7727498, 9605598, 7734243, 7343743, 7734362, 7718118, 5778118, 7656218, 9281123, 8890623, 9281242, 9264998, 7324998, 9203098, 9687373, 9296873, 9687492, 9671248, 7731248, 9609348, 9687347, 9296847, 9687466, 9671222, 7731222, 9609322, 9609123, 9218623, 9609242, 9592998, 7652998, 9531098]

private theorem keys25_correct : keyBlock 900 36 = keys25 := by decide +kernel

private def keys26 : List ℕ := [9367998, 8977498, 9368117, 9351873, 7411873, 9289973, 7418618, 7028118, 7418737, 7402493, 5462493, 7340593, 8965498, 8574998, 8965617, 8949373, 7009373, 8887473, 9371748, 8981248, 9371867, 9355623, 7415623, 9293723, 9371722, 8981222, 9371841, 9355597, 7415597, 9293697, 9293498, 8902998, 9293617, 9277373, 7337373, 9215473]

private theorem keys26_correct : keyBlock 936 36 = keys26 := by decide +kernel

private def keys27 : List ℕ := [9761718, 9371218, 9761837, 9745593, 7805593, 9683693, 7812338, 7421838, 7812457, 7796213, 5856213, 7734313, 9359218, 8968718, 9359337, 9343093, 7403093, 9281193, 9765468, 9374968, 9765587, 9749343, 7809343, 9687443, 9765442, 9374942, 9765561, 9749317, 7809317, 9687417, 9687218, 9296718, 9687337, 9671093, 7731093, 9609193]

private theorem keys27_correct : keyBlock 972 36 = keys27 := by decide +kernel

private def keys28 : List ℕ := [9761747, 9371247, 9761866, 9745622, 7805622, 9683722, 7812367, 7421867, 7812486, 7796242, 5856242, 7734342, 9359247, 8968747, 9359366, 9343122, 7403122, 9281222, 9765497, 9374997, 9765616, 9749372, 7809372, 9687472, 9765471, 9374971, 9765590, 9749346, 7809346, 9687446, 9687247, 9296747, 9687366, 9671122, 7731122, 9609222]

private theorem keys28_correct : keyBlock 1008 36 = keys28 := by decide +kernel

private def keys29 : List ℕ := [9760998, 9370498, 9761117, 9744873, 7804873, 9682973, 7811618, 7421118, 7811737, 7795493, 5855493, 7733593, 9358498, 8967998, 9358617, 9342373, 7402373, 9280473, 9764748, 9374248, 9764867, 9748623, 7808623, 9686723, 9764722, 9374222, 9764841, 9748597, 7808597, 9686697, 9686498, 9295998, 9686617, 9670373, 7730373, 9608473]

private theorem keys29_correct : keyBlock 1044 36 = keys29 := by decide +kernel

private def keys30 : List ℕ := [7792999, 7402499, 7793118, 7776874, 5836874, 7714974, 5843619, 5453119, 5843738, 5827494, 3887494, 5765594, 7390499, 6999999, 7390618, 7374374, 5434374, 7312474, 7796749, 7406249, 7796868, 7780624, 5840624, 7718724, 7796723, 7406223, 7796842, 7780598, 5840598, 7718698, 7718499, 7327999, 7718618, 7702374, 5762374, 7640474]

private theorem keys30_correct : keyBlock 1080 36 = keys30 := by decide +kernel

private def keys31 : List ℕ := [9683624, 9293124, 9683743, 9667499, 7727499, 9605599, 7734244, 7343744, 7734363, 7718119, 5778119, 7656219, 9281124, 8890624, 9281243, 9264999, 7324999, 9203099, 9687374, 9296874, 9687493, 9671249, 7731249, 9609349, 9687348, 9296848, 9687467, 9671223, 7731223, 9609323, 9609124, 9218624, 9609243, 9592999, 7652999, 9531099]

private theorem keys31_correct : keyBlock 1116 36 = keys31 := by decide +kernel

private def keys32 : List ℕ := [9367999, 8977499, 9368118, 9351874, 7411874, 9289974, 7418619, 7028119, 7418738, 7402494, 5462494, 7340594, 8965499, 8574999, 8965618, 8949374, 7009374, 8887474, 9371749, 8981249, 9371868, 9355624, 7415624, 9293724, 9371723, 8981223, 9371842, 9355598, 7415598, 9293698, 9293499, 8902999, 9293618, 9277374, 7337374, 9215474]

private theorem keys32_correct : keyBlock 1152 36 = keys32 := by decide +kernel

private def keys33 : List ℕ := [9761719, 9371219, 9761838, 9745594, 7805594, 9683694, 7812339, 7421839, 7812458, 7796214, 5856214, 7734314, 9359219, 8968719, 9359338, 9343094, 7403094, 9281194, 9765469, 9374969, 9765588, 9749344, 7809344, 9687444, 9765443, 9374943, 9765562, 9749318, 7809318, 9687418, 9687219, 9296719, 9687338, 9671094, 7731094, 9609194]

private theorem keys33_correct : keyBlock 1188 36 = keys33 := by decide +kernel

private def keys34 : List ℕ := [9761748, 9371248, 9761867, 9745623, 7805623, 9683723, 7812368, 7421868, 7812487, 7796243, 5856243, 7734343, 9359248, 8968748, 9359367, 9343123, 7403123, 9281223, 9765498, 9374998, 9765617, 9749373, 7809373, 9687473, 9765472, 9374972, 9765591, 9749347, 7809347, 9687447, 9687248, 9296748, 9687367, 9671123, 7731123, 9609223]

private theorem keys34_correct : keyBlock 1224 36 = keys34 := by decide +kernel

private def keys35 : List ℕ := [9760999, 9370499, 9761118, 9744874, 7804874, 9682974, 7811619, 7421119, 7811738, 7795494, 5855494, 7733594, 9358499, 8967999, 9358618, 9342374, 7402374, 9280474, 9764749, 9374249, 9764868, 9748624, 7808624, 9686724, 9764723, 9374223, 9764842, 9748598, 7808598, 9686698, 9686499, 9295999, 9686618, 9670374, 7730374, 9608474]

private theorem keys35_correct : keyBlock 1260 36 = keys35 := by decide +kernel

private def verifiedKeys : List ℕ := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14 ++ (keys15 ++ (keys16 ++ (keys17 ++ (keys18 ++ (keys19 ++ (keys20 ++ (keys21 ++ (keys22 ++ (keys23 ++ (keys24 ++ (keys25 ++ (keys26 ++ (keys27 ++ (keys28 ++ (keys29 ++ (keys30 ++ (keys31 ++ (keys32 ++ (keys33 ++ (keys34 ++ (keys35)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem keyBlock_check : keyBlock 0 1296 = verifiedKeys := by
  unfold verifiedKeys
  exact
  joinKeys keys0_correct (
  joinKeys keys1_correct (
  joinKeys keys2_correct (
  joinKeys keys3_correct (
  joinKeys keys4_correct (
  joinKeys keys5_correct (
  joinKeys keys6_correct (
  joinKeys keys7_correct (
  joinKeys keys8_correct (
  joinKeys keys9_correct (
  joinKeys keys10_correct (
  joinKeys keys11_correct (
  joinKeys keys12_correct (
  joinKeys keys13_correct (
  joinKeys keys14_correct (
  joinKeys keys15_correct (
  joinKeys keys16_correct (
  joinKeys keys17_correct (
  joinKeys keys18_correct (
  joinKeys keys19_correct (
  joinKeys keys20_correct (
  joinKeys keys21_correct (
  joinKeys keys22_correct (
  joinKeys keys23_correct (
  joinKeys keys24_correct (
  joinKeys keys25_correct (
  joinKeys keys26_correct (
  joinKeys keys27_correct (
  joinKeys keys28_correct (
  joinKeys keys29_correct (
  joinKeys keys30_correct (
  joinKeys keys31_correct (
  joinKeys keys32_correct (
  joinKeys keys33_correct (
  joinKeys keys34_correct (
keys35_correct)))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem enumeratedKeys :
    keyBlock 0 1296 = List.ofFn (fun i : Fin 1296 => key (word i)) := by
  rw [keyBlock, List.ofFn_eq_map]
  have he : List.range' 0 1296 = (List.finRange 1296).map Fin.val := by decide +kernel
  rw [he, List.map_map]
  congr 1
  funext i
  rw [Function.comp_apply, Fin.ofNat_val_eq_self]


private theorem nodup_of_buckets (xs : List ℕ)
    (checks : ∀ r : Fin 64, (xs.filter fun x => x % 64 == r.val).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ?_⟩
    · intro hx
      let r : Fin 64 := ⟨x % 64, Nat.mod_lt x (by decide)⟩
      have he : (x % 64 == r.val) = true := by simp [r]
      have hh := checks r
      rw [List.filter_cons_of_pos (p := fun y : ℕ => y % 64 == r.val) (a := x) (l := xs) he] at hh
      exact (List.nodup_cons.mp hh).1 (List.mem_filter.mpr ⟨hx, he⟩)
    · intro r
      exact List.Nodup.sublist ((List.sublist_cons_self x xs).filter _) (checks r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem keys_nodup : (List.ofFn (fun i => key (word i))).Nodup := by
  rw [← enumeratedKeys, keyBlock_check]
  apply nodup_of_buckets
  intro r
  fin_cases r <;> decide +kernel

theorem upper : ∃ S : Finset Word, S.card = 10 ∧ Resolves S := by
  classical
  let S := Finset.univ.image queries
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by decide +kernel : Function.Injective queries)]
    simp
  · intro x y h
    obtain ⟨i, rfl⟩ := word_surjective x
    obtain ⟨j, rfl⟩ := word_surjective y
    have hk : key (word i) = key (word j) := by
      unfold key
      congr 2
      funext q
      have hh := congrFun h ⟨queries q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
      change hammingDist (word i) (queries q) = hammingDist (word j) (queries q) at hh
      rw [dist_eq, dist_eq, hh]
    exact congrArg word (List.nodup_ofFn.mp keys_nodup hk)


end HammingCertificate
theorem OMA.solution : OMA.R_mo_514640_R1.H1 :=
  HammingCertificate.upper