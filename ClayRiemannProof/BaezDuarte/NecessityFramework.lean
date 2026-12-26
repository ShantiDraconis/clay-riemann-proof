import ClayRiemannProof.BaezDuarte.NecessityFrameworkBase
import ClayRiemannProof.BaezDuarte.Necessity

/-! A conclusão original já é demonstrada pelo mollificador suavizado.
O lema condicional de corte abrupto permanece no módulo base; não se afirma
que as entradas de corte abrupto estejam demonstradas neste repositório. -/

open Filter Topology
open ClayRiemannProof.BaezDuarte

namespace ClayRiemannProof.BaezDuarte.NecessityFramework

theorem necessidade_de_entradas :
    RiemannHypothesis → Tendsto DN atTop (𝓝 0) :=
  ClayRiemannProof.BaezDuarte.Necessity.necessidade

theorem rh_iff_DN_of_entradas :
    RiemannHypothesis ↔ Tendsto DN atTop (𝓝 0) :=
  ClayRiemannProof.BaezDuarte.Necessity.rh_iff_DN

end ClayRiemannProof.BaezDuarte.NecessityFramework
