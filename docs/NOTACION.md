# Notación y glosario

Este documento relaciona tres notaciones:

* la de Belfiore–Bennequin (*Topos and Stacks of Deep Neural Networks*, arXiv:2106.14587v3, abreviado **BB**);
* la de estas notas;
* la de la biblioteca de Lean (`ToposIA/`).

Las notas están en español y el código en inglés. El glosario de la §5 da la correspondencia de los términos.
Seguimos el uso mexicano: *gavilla* = sheaf, *pregavilla* = presheaf.

## 1. La red y su sitio

| Objeto | BB | Notas | Lean |
|---|---|---|---|
| la red: un grafo finito, dirigido y acíclico de capas | Γ | Γ, «la red» | `G : Γ`; las capas son `Γ.V`; la flecha `a → b` es `Γ.adj` |
| capa que recibe de dos o más capas | `a`, con `a′, a″, … → a` | capa convergente, fusión | `Conv a` |
| las capas que llegan a una fusión | *tips* `a′, a″, …` | puntas | `Tip b` (b es punta de alguna fusión) |
| capas de entrada y de salida | *input*, *output* | entradas, salidas | `Input b`, `Output b` |
| el punto nuevo «antes» de la fusión | `A★` | estrella | `Fork.star a h` |
| el punto nuevo que ve la fusión entera | `A` | tang | `Fork.tang a h`; como punto de X, `tang h` |
| una capa como punto | `a` | capa | `Fork.orig a`; como punto de X, `lpt a` |
| el grafo con las bifurcaciones (*forks*) | 𝚪 en negritas (tras invertir las flechas) | Γ̄ | los vértices `Fork G`, las aristas `Fork.Adj` |
| hay un camino de `u` a `v` en Γ̄ | — | `u ⇝ v` | `Fork.Reach u v` |
| la categoría del sitio | `C` | C, un orden parcial | `Fork G` con su orden |
| C sin las estrellas | `X` (también `C_X`) | el poset X | `X G` |
| el orden | las flechas de C | `x ≤ y` si hay un camino `y ⇝ x` en Γ̄ | `x ≤ y` |
| la topología de Grothendieck | `J` | J | `J G` |
| X como espacio topológico (abiertos = conjuntos inferiores) | topología de Alexandrov | X con la topología de Alexandrov inferior | `XTop G` |
| una red dada por su lista de aristas | — | — | `ofEdges` |

**El fork en BB (p. 10).** En una capa convergente `a` con puntas `a′, a″, …`, BB insertan dos objetos `A★` y `A`
con flechas `a′ → A★`, `a″ → A★`, …, `A★ → A` y `a → A`. Llaman *tines* (dientes) a las flechas `a′ → A★`,
*tang* (o *socket*) a la flecha `A★ → A`, y *handle* (mango) a la flecha `a → A`. En la p. 16 llaman *tang* al
punto `A`. Aquí *tang* es siempre el punto `A`. En cuchillería, la palabra española para *tang* es *espiga*;
conservamos *tang* para no alejarnos del artículo.

**Hacia dónde van las flechas.** Γ̄ tiene las flechas `A → A★`, `A★ → a′` y `A → a`. Cada arista `x → y` de Γ
con `y` no convergente se conserva. Así, `x ≤ y` quiere decir que lo que ve `x` se calcula a partir de lo que ve
`y`. En el orden de X, **arriba sabe más**:

* la tang está arriba de sus puntas y de su capa;
* las salidas son minimales;
* los elementos maximales son entradas o tangs (Thm 1.2, `isMax_cases`).

## 2. El funcionamiento y los datos

| Objeto | BB | Notas | Lean |
|---|---|---|---|
| actividades de la capa `b` | `X_b` | `E_b` | `N.E b` |
| pesos de la capa `b` | `W_b` | `W_b` | `N.W b` |
| la función de la capa | `X^w_{bB}` | `f_b` | `N.f b` |
| los pesos entrenados | `w` | `w` | `N.w` |
| las entradas de una muestra | `ξ₀` | `ε(ω)` | `N.ε ω` |
| la red con datos | — | `N` | `N : Net G Ω` |
| la pregavilla de funcionamiento | `X^w` | `X^w` (pasos locales) | `Xw N.f N.w` |
| su valor en `y` | el producto (en la tang) | `Loc(y)`, pasos hacia adelante locales en `↓y` | `Loc N.f N.w y` |
| el paso hacia adelante | `ξ(w)` | la corrida de `ω` | `run N ω`; en `Backprop`, `fwd` |
| la gavilla de actividad en `(C, J)` | — | `S` | `activitySheaf` |
| lo que ve el punto `y` | — | el observable `obs_y` | `obs N y` |
| las muestras que `y` no distingue | el cociente `D_U` del funcionamiento semántico (§2.3, p. 34), en su forma más fina | los estados de `y`, una partición de Ω | `states N y` |
| el espacio de muestras | — | Ω, finito | `Ω` con `[Fintype Ω]` |
| una proposición sobre los datos | — | `P ⊆ Ω` | `P : Set Ω` |
| `y` decide `P` | «la actividad predice `P`» (§2.3, p. 34); la saturación del Lema 2.4; el paso de negación `π★¬P = ¬π★P` de la prueba del Lema 3.2 | ningún estado de `y` mezcla `P` y `¬P` | `Decided N y P` |
| el estado de `ω` en `y` | un elemento del cociente `D_U` | las muestras que `y` no distingue de `ω` | `state N y ω` |
| la teoría que expresa `y` en `ω` | `S_U` aplicado a la clase de `ω`, una teoría de `Θ_U` (§2.3, p. 34) | lo que `y` decide y vale en `ω` | `theory N y ω` |
| el estado de `ω` predice `P` | «predicts» (p. 34) | el estado está dentro de `P` o de `¬P` | `predicts N y ω P` |
| la información lógica cruda | p. 34 | la fracción de las decisiones pedidas `D` que predice el estado, promediada con la ley `μ` | `crudeInfo N μ y D` |
| condicionar la teoría `T` por `Q` | `Q.T = T∣Q = (Q ⇒ T)` (def. 3.1) | `¬Q ∪ T` | `CBH.cond T Q` |
| la medida de un conjunto de muestras | — | `m(T)` | `CBH.m p T` |
| el contenido de una teoría | `c(T)` (Carnap y Bar-Hillel, p. 67) | la medida de lo que `T` excluye | `CBH.content p T` |
| la doble diferencia de `ψ` | (3.61) | `ψ(T∣Q) − ψ(T) − ψ(T′∣Q) + ψ(T′)` | `CBH.dd ψ Q T T'` |
| la saturación en `x` | `π^★ = λ`, la imagen directa (p. 51), sobre datos | las muestras cuyo estado en `x` toca `P` | `sat N x P` |
| el lenguaje de `x` dentro del de `y` (`x ≤ y`) | `π_★ = τ′`, la imagen inversa (p. 51), sobre datos | lo decidido en `x` es decidido en `y` | `decided_mono` |

## 3. Lógica interna, información, simetría y aprendizaje

| Objeto | BB / fuente | Notas | Lean |
|---|---|---|---|
| la imagen de los datos | — | `D ↪ X^w` | `dataImage` |
| los estados mezclados | — | `M_P = D_P ⊓ D_¬P` | `mixedStates N P` |
| los valores de verdad globales | subobjetos de 1 | conjuntos inferiores de X | `truthEquiv` |
| los puntos que no deciden `P` | — | `U_P` | `undecided N P` |
| la verdad de «∃ s ∈ S» | — | la imagen de `S → 1` | `existsTruth` |
| una ley de probabilidad | — | `p` | `p : Ω → ℝ` con `VigneauxSite.IsLaw p` |
| entropía de Shannon (log natural) | `H` (Baudot–Bennequin, Vigneaux) | `H` | `VigneauxSite.Hs` (particiones), `Entropy.H` (observables) |
| condicionamiento promediado | `X.f` | `X.f` | `VigneauxSite.act`, `Entropy.avg` |
| entropía condicional | — | `H(P ∣ y)` | `condEnt` |
| información mutua | — | `I(y ; P)` | `mutualInfo` |
| la etiqueta de `P` | — | la partición `{P, ¬P}` | `labelOf P` |
| el grupo de simetrías | `Gₐ` | `K` | `K` con `[Group K]` |
| los subconjuntos invariantes | subobjetos de un `Gₐ`-conjunto | `K`-conjuntos invariantes | `Invariance.invariantSets` |
| los caminos de `a` a `n` | `Ω_a` | caminos | `Pth` |
| la fórmula «y decide P» | — | `φ_y = ⋀_c (m_c − 1/2)` | `decidedFormula N y` |
| la semántica suave con dureza `p` | `⟦φ⟧_p` (Flinkow et al.) | `⟦φ⟧_p` | `QLL.semP` |
| la semántica booleana | `⟦φ⟧_B` | `⟦φ⟧_B` | `QLL.semB` |
| la conjunción y la disyunción suaves | `∩ᵖ`, `∪ᵖ` | `∩ᵖ`, `∪ᵖ` | `QLL.capP`, `QLL.cupP` |
| la pérdida | — | `L_p(y, P)` | `decidedLoss N p y P` |

## 4. Choques de notación

| Símbolo | En BB | Aquí |
|---|---|---|
| Ω | el clasificador de subobjetos; `Ω_a` son caminos | el espacio de muestras |
| X | `X_b` son actividades y `X^w` la pregavilla | el poset X. Las actividades son `E_b`; `X^w` se conserva |
| G | el grupo `Gₐ` | la red `G : Γ`. El grupo es `K` |
| tang | en rigor, la flecha `A★ → A` (p. 10) | el punto `A`, como en BB p. 16 |
| decidir | — | medibilidad: `P` es función de lo que ve `y`. No tiene que ver con computabilidad. En aprendizaje automático, una sonda sin restricciones y sin error |
| estado | un valor de actividad («spaces of states of activity», p. 19) | una clase de muestras que el punto no distingue; en una capa equivale a su actividad (`states_layer`). En aprendizaje por refuerzo, «estado» es otra cosa: el resumen que guarda el agente |
| `r ≤ s` entre particiones | — | `r` es **más fina** que `s` (convención de Mathlib para `Setoid`) |
| H | la entropía; también la cohomología `H¹` | la entropía; `H¹` sólo en la sesión 7 |
| `π^★`, `π_★` | `π^★ ⊣ π_★`; en su lectura topológica (p. 51), `π^★` es la imagen directa y `π_★` la imagen inversa | lo mismo. Ojo: para conjuntos y topos, la notación habitual llama `f^★` a la imagen inversa |
| `c(T)` | el contenido de Carnap y Bar-Hillel | `CBH.content`; no confundir con la `c = (σ₁σ₂)³` del grupo de trenzas (§4.4) |

## 5. Glosario español–inglés

| Español | English |
|---|---|
| gavilla | sheaf |
| pregavilla | presheaf |
| sitio | site |
| topología de Grothendieck | Grothendieck topology |
| criba | sieve |
| criba cubriente, cubierta | covering sieve |
| sección global | global section |
| familia compatible | compatible family (matching family) |
| pegado | gluing |
| topos | topos |
| subobjeto | subobject |
| clasificador de subobjetos | subobject classifier |
| valor de verdad | truth value |
| conjunto inferior | lower set |
| orden parcial, poset | partial order, poset |
| elemento minimal / maximal | minimal / maximal element |
| topología de Alexandrov | Alexandrov topology |
| forzar (semántica de Kripke–Joyal) | to force (Kripke–Joyal semantics) |
| tercero excluido | excluded middle |
| doble negación | double negation |
| sombra clásica | classical shadow |
| capa | layer |
| capa convergente, fusión | convergent layer, merge |
| punta | tip |
| diente | tine |
| estrella `A★` | star `A★` |
| tang (espiga) | tang |
| mango | handle |
| peso | weight |
| actividad | activity |
| paso hacia adelante | forward pass |
| paso hacia adelante local | local forward pass |
| retropropagación | backpropagation |
| muestra | sample |
| observable | observable |
| estado | state |
| partición más fina / más gruesa | finer / coarser partition |
| refinar | to refine |
| decidir una proposición | to decide a proposition |
| estado mezclado | mixed state |
| ley de probabilidad | probability law |
| soporte completo | full support |
| entropía (condicional) | (conditional) entropy |
| información mutua | mutual information |
| regla de la cadena | chain rule |
| cociclo, coborde | cocycle, coboundary |
| condicionamiento promediado | averaged conditioning |
| desigualdad de procesamiento de datos | data-processing inequality |
| sinergia | synergy |
| cifrado de un solo uso | one-time pad |
| equivariante | equivariant |
| órbita | orbit |
| convolución | convolution |
| pérdida | loss |
| dureza | hardness |
| asignación suave / dura | soft / hard assignment |
| teorema del signo | sign theorem |
| sonda | probe |
| información utilizable | usable information |
| plano de información | information plane |
| separar con margen | separate with a margin |
| estimador por cubetas | binning estimator |
| pila | stack |
| fibración (de Grothendieck) | (Grothendieck) fibration |
| fibración escindida | split fibration |
| grupoide | groupoid |
| categoría de modelos | model category |
| objeto fibrante | fibrant object |
| cofibración | cofibration |
| producto fibrado | pullback, fibered product |
| mónada | monad |
| cogavilla | cosheaf |
| complejo bar | bar complex |
| topos locálico | localic topos |
| marco | frame |
| espacio sobrio | sober space |
| Ω-conjunto, identidad difusa | Ω-set, fuzzy identity |
| espectro primo | prime spectrum |
| anillo local | local ring |
| despliegue universal | universal unfolding |
| cúspide, pliegue | cusp, fold |
| grupo de trenzas | braid group |
| lógica lineal | linear logic |
| negación tensorial | tensorial negation |

## Lecturas en español

* X. Caicedo, *Lógica de los haces de estructuras* (1995): la lectura geométrica de la doble negación que usa
  `ToposIA/DoubleNeg.lean`.
* J. R. Pérez Buendía (CIMAT Mérida), serie de tres cursos del Posgrado en Matemáticas de la UNAM sobre matemáticas
  condensadas; el segundo, *Sitios, gavillas y condensación*, trata los sitios de Grothendieck y las categorías de
  gavillas ([temario del primer curso](https://matematicas.posgrado.unam.mx/wp-content/uploads/2025/07/Perez-Buendia-Rogelio_temario.pdf),
  2025).
* J. R. Pérez-Buendía, *El mar que envuelve a las piedras: espacios de Stone, profinitos y su papel en la aritmética
  contemporánea*, arXiv:2511.21128 (2025). La dualidad de Stone está detrás de la sesión 5: en un conjunto finito,
  las subálgebras booleanas de `𝒫(Ω)` y las particiones de Ω son lo mismo, y lo que decide un punto (un álgebra)
  y sus estados (una partición) son dos caras de la misma información.
* J. A. Alonso Jiménez (Universidad de Sevilla), [Calculemus](https://www.glc.us.es/~jalonso/calculemus/):
  ejercicios de demostración con Lean 4 y Mathlib, en español, con varias soluciones cada uno. Sirve para practicar
  Lean antes y durante el seminario.
* O. Antolín Camarena (Instituto de Matemáticas, UNAM), *A whirlwind tour of the world of (∞,1)-categories*,
  Contemp. Math. 657, AMS, pp. 15–61; arXiv:1303.4669. En inglés; es el contexto de categorías superiores para las
  pilas de BB §2–3 ([bb/cap2.md](bb/cap2.md)).
