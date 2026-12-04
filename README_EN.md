# Nickel

**Switch Language**: [简体中文](https://github.com/QGMoe/Nickel/blob/master/README.md) | **English**

<img src="https://raw.githubusercontent.com/QGMoe/Nickel/refs/heads/master/icon/Nickel-4-1.png" alt=""/>

Nickel (镍) is a modern game command library for Minecraft Java 1.12.2, developed for the Forge, Cleanroom and Outlands loader platforms. Nickel is not a clone or port of Brigadier: it was designed and built from scratch during the development of the mod OrbTellusCraft (天圆地方), based on real needs and pain points. Nickel is still in early development; neither API stability nor the usability of its features is guaranteed.

Nickel differs from Brigadier in many design decisions, but both use fluent builders and nested indentation in their code style. Because the style is similar while the design is not, please pay attention to where Nickel and Brigadier diverge on similar-looking designs, so that blindly applying Brigadier experience doesn't lead to weird problems. If you develop with an AI agent, keep in mind that AI is not familiar with Nickel's overall design and tends to run into trouble when writing commands the Brigadier way, so it is recommended to let the AI get familiar with Nickel before starting development.

## Features

### Command Building

With Nickel, developers don't have to write spaghetti code (a real pain point in the 1.12.2 community) and can instead write elegant code like this:

```java
@Nonnull
public static ICommand create(){
    return new CommandBuilder("givefluid")
            .require(2)
            .require("command.givefluid").allow(DefaultPermissionLevel.OP).register() // hooks into the Forge permission API
//          .usage("not needed, it can be generated automatically")
            .then($fluid("fluid")
                    .translate("nickel.example.givefluid.fluid.name") // i18n for the node name
                    .then($players("target")
                            .comment("nickel.example.givefluid.target.comment") // add a comment to the parameter
                            .translate("nickel.example.givefluid.target.name")
                            .asOptional() // defaults to the sender when omitted
                            .then($NBT("tag")
                                    .translate("nickel.example.givefluid.tag.name")
                                    .asOptional()
                                    .defaultAs((node, ctx) -> new NBTTagCompound())
                                    .then(execute(ctx -> {
                                        final Fluid fluid = ctx.get("fluid", FluidSelectorNode.class); // optionally pass the parameter node class to guarantee the return type
                                        final ItemStack bucket = FluidUtil.getFilledBucket(
                                                new FluidStack(fluid, Fluid.BUCKET_VOLUME, ctx.get("tag")));
                                        if (bucket.isEmpty()) throw new NickelRuntimeException(translation("nickel.example.givefluid.no_bucket", fluid.getName())); // convenience methods for rich text building and a dedicated exception class
                                        for (final Entity player : ctx.getEntities("target"))
                                            ItemHandlerHelper.giveItemToPlayer((EntityPlayer) player, bucket.copy());
                                        ctx.notifyCommandListener("nickel.example.givefluid.success", fluid.getLocalizedName(null));
                                    })))))
            .build();
}
```
The code above implements a command /givefluid, similar to vanilla /give but giving fluid buckets instead. Implemented with Nickel, it takes just a dozen or so lines of code to get tab completion, type checking, syntax checking, internationalisation (i18n) and more. Anyway, it just saves you a whole lot of hassle~

### NBT Library

Nickel implements a complete set of libraries for SNBT parsing, NBT Paths and NBT matching, and backports a lot of syntax from newer versions. Nickel also extends what NBT Paths can do, letting them support method calls (what?!).

For example, Nickel's SNBT parser can parse SNBT like this:

```snbt
{
    id: 'minecraft:leather_chestplate',
    Count: 1b,
    tag: {
        display: {
            Name: '\u00A7d镍 \N{SNOWFLAKE} Nickel',
            Lore: ["\U0001F338 にこにこに \U0001F338", 'Made with \N{BLACK HEART SUIT} \x26 Nickel',],
            color: 0xF2_5C_9A,
        },
        HideFlags: 0b0011_1111,
        Unbreakable: bool(1),
        ench: [{id: 34s, lvl: 0x7FFFs},],
        AttributeModifiers: [{
            AttributeName: "generic.movementSpeed",
            Name: "nickel",
            Amount: .15,
            Operation: 2,
            UUIDMost: 0x0123_4567_89AB_CDEFl,
            UUIDLeast: -1_000_000_000_000l,
        }],
        nickel: {
            owner: uuid("1f2e3d4c-5b6a-7980-1a2b-3c4d5e6f7a8b"),
            capacity: 2.5e3f,
            mask: 240ub,
            limit: 4_294_967_295u,
        },
    },
}
```

Of these, the SNBT Operation feature is extensible. Just put the @SNBTFunction annotation on a suitable method, and you can add a new SNBT Operation right away!

For example, OrbTellusCraft's test code registers an operation as follows to make its test cases more readable ([source](https://raw.githubusercontent.com/QGMoe/GeoCraft/ac379f0b0614b50d2c69f4050a12bfc0b8b1eb82/common/src/test/java/moe/qingu/geocraft/world/scheduler/%E5%8F%AF%E6%B5%8B%E8%AF%95%E7%9A%84%E8%AE%A1%E5%88%92%E5%88%BB.java)):

```java
@Nonnull
@SNBTFunction(name = "blockOf")
@SuppressWarnings("unused")
public static NBTTagInt 标签化方块(final @Nonnull NBTTagString block){
    return new NBTTagInt(Block.REGISTRY.getIDForObject(方块原料._全构造器_.进行映射(词块.of(block.getString())).getBlock()));
}
```

With that, a test case only needs to say ([source](https://raw.githubusercontent.com/QGMoe/GeoCraft/ac379f0b0614b50d2c69f4050a12bfc0b8b1eb82/common/src/test/resources/data/world/schedule/packed/%EF%BC%88%E5%8F%8D%EF%BC%89%E5%BA%8F%E5%88%97%E5%8C%96/%E6%B5%8B%E8%AF%95V1.in.snbt)):

```
{
  "version": 1,
  "totalWorldTime": 1000L,
  "block_updating_entries": [
    {"id": blockOf("〇"), "pos": [I;1,1,1], "time": 1},
    {"id": blockOf("石"), "pos": [I;3,64,7], "time": 20},
    {"id": blockOf("圆"), "pos": [I;0,255,0], "time": 100},
    {"id": blockOf("基"), "pos": [I;15,0,15], "time": 0},
    {"id": blockOf("石"), "pos": [I;19,100,23], "time": 50},
    {"id": blockOf("〇"), "pos": [I;5,256,5], "time": 10}, #should be discarded
    {"id": blockOf("〇"), "pos": [I;5,-1,5], "time": 10} #should be discarded
  ]
}
```

Note that Nickel's parser does not support comments; the comments here are handled specially when the test cases are loaded.

Nickel also provides the NBT Path syntax and related features that only exist in 1.14+, and adds its own NBT Path methods on top. Just like SNBT Operations, other mods can add their own methods through annotations.

### Client Features

Although Nickel is mainly a library, commands built with Nickel automatically gain some unique features, including a simple client-side hint and error reporting system (requires Nickel to be installed on the client). It may not look as polished as other client-side completion mods, but the information it provides is by no means bare-bones:

![](https://files.seeusercontent.com/2026/12/04/W4nq/pasted-image-1796366918732.webp)

![](https://files.seeusercontent.com/2026/12/04/a9Jc/pasted-image-1796367005239.webp)

On top of that, it can also output nicely formatted SNBT:

![](https://files.seeusercontent.com/2026/12/04/Egr8/pasted-image-1796367147486.webp)

Please note that Nickel is not a command completion or syntax highlighting mod: only commands built with Nickel get the client features above.

## Notes

- Don't confuse Nickel with Brigadier;
- Remember to say にこにこに～;
- If you are looking for a better command completion or syntax highlighting mod, Nickel is not for you at the moment;
- Forge users, don't download the Cleanroom/Outlands build by mistake, and vice versa;
- Nickel is still in early development; if you use it, watch out for API changes;
- Some of Nickel's features only take effect in a Cleanroom/Outlands environment, such as the \N{} escape.

## Writing Code for This Mod

### Contributing to the Mod Itself

If you are not satisfied with some part of this mod and want to improve it, you are welcome to contribute code through a **Pull Request** on GitHub.

For now, developing this mod requires a **Java 25 JDK**. The mod is developed with both RetroFuturaGradle and the Unimined toolchain customised by the Cleanroom team. The build process is currently copied over from [OrbTellusCraft](https://github.com/QGMoe/GeoCraft); see there for the details.
