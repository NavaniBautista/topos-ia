# Lo que hacemos aquí, de principio a fin

Jorge Navani Bautista Serrano, investigador independiente. Diciembre de 2026.

*Para quien llega por primera vez. Casi sin fórmulas y sin código. Los nombres entre comillas invertidas son
teoremas de la biblioteca, para quien quiera comprobar.*

---

## 1. La pregunta

Una red neuronal recibe una entrada (una imagen, una frase) y la transforma capa por capa hasta dar una respuesta.
En el camino, cada capa guarda algo de la entrada y pierde algo. La pregunta de fondo es sencilla de decir: **¿qué
sabe cada parte de la red sobre lo que entró?**

En la práctica se responde con experimentos. El más común es la **sonda**: se entrena un clasificador pequeño sobre
las actividades de una capa y se ve si adivina una propiedad de la entrada. Funciona, pero la respuesta depende de la
sonda que uno escoja. Si la sonda es poderosa, encuentra en cualquier capa todo lo que había en la entrada, y si es
débil, puede no encontrar nada en una capa que sí tiene la información. Con la teoría de la información pasa algo
parecido: en una red determinista, la información mutua entre la entrada y una capa es constante o infinita, y medirla
con cubetas mide en realidad cómo se agrupan las actividades. Falta un vocabulario preciso.

Este proyecto propone uno, demuestra sus propiedades con una computadora y lo enseña en un seminario.

## 2. La propuesta de Belfiore y Bennequin

En 2021, Jean-Claude Belfiore y Daniel Bennequin publicaron *Topos and Stacks of Deep Neural Networks* (BB), un texto
de 139 páginas, más la bibliografía. Su idea central es que **toda red neuronal define un topos**.

Un **topos** se puede pensar como un universo de conjuntos que varían. Aquí varían a lo largo de la red: en cada
punto de la red hay un conjunto, por ejemplo el de las actividades posibles de una capa, y hay reglas que dicen cómo
pasar de un punto a otro. Un topos tiene su propia lógica. En ella, un enunciado no es simplemente verdadero o
falso: su valor de verdad es **la región de la red donde vale**.

BB describen en ese lenguaje el paso hacia adelante, los pesos y el aprendizaje, y en los capítulos siguientes
proponen mucho más: invariancias, lenguajes, información semántica, homotopía, memorias. Es un texto visionario, con
muchos enunciados sin demostración. Los propios autores advierten algo importante (BB, p. 18): el funcionamiento
ordinario de una red **no usa** la riqueza de la lógica del topos. Esa observación es el punto de partida de este
proyecto.

## 3. Por qué hace falta cirugía: los forks

Si una capa recibe de una sola capa, se calcula a partir de ella, y el orden natural de la red («a alimenta a b»)
dice la verdad. Pero si una capa recibe de dos, una **fusión**, no se calcula a partir de ninguna de las dos por
separado, sino del par. El orden natural miente: diría que la fusión se calcula a partir de cada entrada.

BB arreglan esto con una cirugía. En cada fusión insertan dos puntos nuevos: la **estrella**, que reúne a las capas
que llegan, y la **tang**, que representa el par completo justo antes de la fusión. El resultado es un orden parcial
X con un significado preciso:

> en X, un punto está **debajo** de otro cuando lo que ve se calcula a partir de lo que ve el de arriba.

Arriba de todo sólo hay entradas y tangs, y abajo de todo, salidas y puntas. Arriba sabe más.

## 4. Lo primero que hicimos: el capítulo 1 de BB, en Lean

**Lean** es un asistente de demostraciones: un programa que verifica, paso por paso, que una demostración es
correcta. **Mathlib** es su biblioteca de matemáticas, escrita por una comunidad de cientos de personas. Pusimos en
Lean el capítulo 1 de BB: el grafo con forks, el orden X, el sitio, la topología y el topos, en sus tres formas
equivalentes (`cor_1`, `cor_2`), y la descripción de la topología como la generada por los forks, con la fórmula
cerrada de Caramello y Lafforgue (`J_eq_gen`).

Al hacerlo aparecieron **imprecisiones de redacción** en BB §1, cada una con un contraejemplo de cuatro capas,
demostrado en Lean (`ToposIA/Errata.lean`). La más importante dice que en la tang no se puede poner «el producto» de
las actividades que llegan, como sugiere el texto: con caminos de distinta longitud, eso ni siquiera define un objeto
del topos. La corrección es poner en la tang los **pasos hacia adelante locales**: las actividades de todo lo que está
debajo, con las ecuaciones de la red que se pueden verificar ahí. Con eso, el paso hacia adelante de cada entrada es
exactamente la única sección global con esa entrada (`section_input_unique`). No son refutaciones: con la lectura
correcta, los enunciados que importan son verdaderos.

## 5. Los datos: la idea de BB §2.3, hecha precisa

La idea viene del propio BB. En §2.3 llaman **funcionamiento semántico** a un cociente de las actividades de cada
capa, con un mapa que manda cada clase a una teoría. Proponen además una **información lógica cruda**: la proporción
de las decisiones pedidas que la actividad de una capa predice, promediada sobre las entradas (p. 34). Lo dejan como
esbozo, sin teoremas. Aquí se hace preciso con un solo ingrediente: **un conjunto finito de muestras**, los datos con
que se alimenta la red.

En cada punto de X, cada muestra produce algo que ese punto ve. Las muestras que un punto no puede distinguir forman
uno de sus **estados**, de modo que cada punto parte los datos en estados. Al bajar por la red, las particiones sólo
se hacen más gruesas (`states_mono`): lo que una capa confunde, ninguna capa de abajo lo vuelve a separar.

Esa familia de particiones es **el** objeto del proyecto. De ella se leen cuatro cosas:

* **Lógica.** Un punto **decide** una proposición sobre los datos cuando la proposición es función de lo que el
  punto ve. Es una sonda sin restricciones y sin error. Lo que decide un punto forma un álgebra booleana, que crece
  hacia arriba (`decidedAlgebra_mono`), y en una fusión la tang sabe exactamente lo que sus puntas saben juntas
  (`states_tang`). La lógica del topos aparece aquí: el valor de verdad de «algún estado mezcla la proposición» es
  la región de la red que no la decide (`exists_mixed_eq_undecided`). Es una respuesta concreta a la advertencia de
  BB, en la dirección que ellos mismos sugieren en §2.3: con datos, la lógica del topos sí dice algo.
* **Información.** Con una ley de probabilidad en las muestras, cada partición tiene una entropía de Shannon y una
  información mutua con cualquier etiqueta. Ambas crecen hacia arriba (`mutualInfo_monotone`). Y lo central:
  **decidir es tener información completa** (`decided_iff_mutualInfo`, si la ley no ignora ninguna muestra).
* **Simetría.** En una red equivariante, como una red convolucional, lo que se decide es estable bajo la simetría
  (`decided_smul`). Una capa lineal equivariante tiene tantos parámetros libres como órbitas tiene el grupo en
  los pares de neuronas (`finrank_invWeights`), y para las traslaciones las capas equivariantes son exactamente las
  convoluciones.
* **Aprendizaje.** La fórmula de la derivada de BB es una suma sobre caminos (`lemma_1_1`). Además, la frase
  «ningún estado mezcla la proposición» se escribe en la lógica cuantitativa de Flinkow, Komendantskaya, Capucci y
  Monahan. Su valor suave es una pérdida cuyo **signo** dice si el punto decide la proposición
  (`decidedLoss_neg_iff_of_card`), y su versión con estados suaves es diferenciable en los pesos
  (`network_loss_contDiff`).

**Un ejemplo que cabe en un pizarrón.** La red `xn` tiene un bit de dato `d`, un bit de ruido `n`, una fusión que
calcula `d xor n` y una copia de `d`. La tang de la fusión ve el par, distingue las cuatro muestras y decide todo
(`XorNet.tang_injective`). La fusión no decide el dato, porque dos muestras con datos distintos le dan la misma
actividad. Con ruido uniforme, además, no tiene ninguna información sobre él: es un cifrado de un solo uso. Y «`d
xor n` es verdadero» lo decide el par pero ninguna entrada sola, que es el ejemplo clásico de sinergia. La sesión 1
del seminario hace todo esto a mano, en Lean y en Python.

## 6. Lo que esto NO dice

Esta es la parte más importante para quien viene del aprendizaje automático.

* **Decidir exacto es trivial en dos extremos.** Si una capa distingue todas las muestras, decide todo
  (`decided_of_injective`), y eso es lo habitual en una red con actividades reales y datos finitos. Si se le suma un
  ruido que puede tomar cualquier valor, no decide ninguna proposición no trivial sobre el dato. Lo interesante está
  en medio: actividades discretas o cuantizadas, ruido acotado y estados agrupados. Con ruido acotado, decidir es
  separar con margen, la idea exacta detrás de la robustez. La información tiene el mismo problema en redes
  deterministas; es el debate sobre el «plano de información» de las redes profundas.
* **Información disponible no es información utilizable.** La teoría mide lo que está, no lo que es fácil de
  extraer. Un clasificador lineal puede fallar en una capa que decide; para eso existe la teoría de la información
  utilizable (Xu et al., 2020).
* **Sólo datos finitos.** Las leyes continuas quedan fuera.
* **Nada sobre el entrenamiento.** No se demuestra que entrenar baje la pérdida, ni que la pérdida del signo sea útil
  en la práctica.
* **No todo BB en la biblioteca principal.** En ella están el capítulo 1, el caso de los grupos de §2.1 y lo que se
  lee sobre datos de §2.3 y §3.1–3.4: la saturación del Lema 2.4, el paso de negación del Lema 3.2, la teoría que
  expresa cada punto, la información cruda y el Thm 2.1 sobre datos. El resto está en la biblioteca `BB`, que tiene
  una versión formal de cada enunciado numerado del artículo; muchas valen en un modelo o en un caso particular, y
  varias son erratas. [bb/README.md](bb/README.md) lo lee de principio a fin. La parte difícil de la cohomología de
  la información no está demostrada. El «Teorema 1.1» de BB, que dice que la retropropagación es un flujo de
  transformaciones naturales, no es un enunciado preciso en el artículo; la biblioteca `BB` demuestra una lectura
  (`BB.thm_1_1`).

## 7. Cómo sabemos que es verdad, y qué garantiza eso

Lean verifica cada demostración. No hay pasos aceptados sin prueba ni axiomas fuera de los tres estándar de Lean.
Además, una verificación automática, con un solo comando:

* congela los enunciados, de modo que ningún cambio pasa sin registrarse;
* rompe a propósito 63 definiciones clave y exige que cada una haga fallar la compilación;
* contrasta los ejemplos con un programa independiente en Python sobre 400 redes al azar;
* comprueba que cada enunciado citado en la documentación sea el de la biblioteca.

Pero Lean sólo garantiza que las demostraciones prueban los enunciados **tal como están escritos**. Que un enunciado
diga lo que uno cree que dice es una pregunta humana. Por eso cada resultado del seminario se presenta con su
enunciado exacto y con un recuadro de **lo que NO dice**, y por eso hubo auditorías hostiles que encontraron
relatos falsos y los corrigieron. El relato de que la información «se pierde y se recupera» era uno de ellos: la tang
está arriba de la fusión, no después.

## 8. Qué es nuevo y qué no

**No es nuevo:** la idea del topos de una red y la de leer la semántica en cocientes de las actividades (BB),
la sinergia del xor (Williams y Beer), la desigualdad de
procesamiento de datos, los resultados de equivariancia (Ravanbakhsh et al.; Kondor y Trivedi), las cotas del
log-suma-exp y la derivada como suma sobre caminos.

**Es de este proyecto**, hasta donde encontramos:

* una versión formal y verificada de cada enunciado numerado de BB (el capítulo 1 en el núcleo, el resto en la
  biblioteca `BB`), con sus imprecisiones corregidas y demostradas;
* la forma precisa del funcionamiento semántico que BB esbozan en §2.3: la familia de particiones de los datos
  como el objeto único del que salen la lógica, la información, la simetría y el aprendizaje;
* el puente «decidir es información completa» y la pérdida cuyo signo decide, en ese marco;
* un seminario en el que cada afirmación es un teorema verificado.

No encontramos otra formalización de BB (búsqueda de diciembre de 2026).

## 9. El seminario

Son diez sesiones de 90 minutos, para un público mixto de matemáticas y de aprendizaje automático. Basta con álgebra
lineal y órdenes parciales; el topos se construye en el camino.

Cada sesión empieza con un ejemplo y una pregunta. Cada resultado se presenta en cuatro capas: la intuición, el
enunciado, el enunciado en Lean y lo que NO dice. El código de Lean se puede saltar sin perder el hilo. Hay ejercicios
en Lean con soluciones verificadas, laboratorios en Python para quien no use Lean, preguntas de discusión, un resumen
y notas bibliográficas. El formato toma como modelo a los buenos libros de texto, como el de Sutton y Barto sobre
aprendizaje por refuerzo: un ejemplo extendido primero, las matemáticas pesadas en recuadros que se pueden saltar y la
historia de las ideas al final de cada capítulo.

Al terminar, quien participe se lleva:

* un vocabulario preciso para «lo que una capa sabe»;
* la teoría de topos aprendida sobre un objeto concreto;
* práctica en formalizar matemáticas;
* una lista de problemas abiertos que pueden ser proyectos (sesión 10).

## 10. Para seguir

* [GUIA.md](GUIA.md): la teoría completa, en el orden de las sesiones.
* [NOTACION.md](NOTACION.md): la notación, un glosario español–inglés y lecturas en español.
* [MAPA_BB.md](MAPA_BB.md): qué dice cada parte de BB y qué está demostrado.
* [bb/README.md](bb/README.md): BB de principio a fin, citando el Lean de cada resultado.
* [INSTALAR.md](INSTALAR.md): cómo instalar todo, con tiempos medidos.
* [Seminario/](../Seminario/): las notas, los ejercicios y los laboratorios de cada sesión.
* J.-C. Belfiore y D. Bennequin, *Topos and Stacks of Deep Neural Networks*, arXiv:2106.14587.
