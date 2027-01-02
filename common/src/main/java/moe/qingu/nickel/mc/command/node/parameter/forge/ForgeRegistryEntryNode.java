/*
 * Copyright 2026 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2026 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.mc.command.node.parameter.forge;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.util.ResourceLocations;
import net.minecraft.util.ResourceLocation;
import net.minecraft.util.registry.IRegistry;
import net.minecraftforge.registries.IForgeRegistry;
import net.minecraftforge.registries.IForgeRegistryEntry;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

import static moe.qingu.nickel.text.Texts.translation;

/**
 * @author QiguaiAAAA
 */
public abstract class ForgeRegistryEntryNode<E extends IForgeRegistryEntry<E>, S,B> extends TokenizeParameterNode.Single<E,S,B> {

    protected ForgeRegistryEntryNode(@Nonnull final String name,
                                     @Nonnull final OptionalMode optional,
                                     @Nullable final ICommandNode<? super S,? super B> child,
                                     @Nullable final String localizedName,
                                     @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
    }

    @Nonnull
    @Override
    public final E parse(@Nonnull final String token,
                   @Nonnull final CommandContext<? extends S> context) throws NickelException {
        final String[] split = token.split(":");
        if(split.length>2) context.input.panic(translation("nickel.command.parameter.checker.resource_location.invalid.repeat"));
        else if(split.length==2&&split[0].contains("/"))
            context.input.panic(translation("nickel.command.parameter.checker.resource_location.invalid.slash"));
        final ResourceLocation rl = new ResourceLocation(token);
        return parse(rl, context);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        return ResourceLocations.CLAIM_RESOURCE_LOCATION.judge(input);
    }

    @Nonnull
    public abstract E parse(@Nonnull final ResourceLocation rl,
                            @Nonnull final CommandContext<? extends S> context) throws NickelException;

    @Nonnull
    public abstract IForgeRegistry<E> getRegistry();

    @Nonnull
    @Override
    public String serialise(@Nonnull final E e) {
        final ResourceLocation r = getRegistry().containsValue(e)?getRegistry().getKey(e):e.getRegistryName();
        if(r == null) return "";
        return r.toString();
    }

    @Nonnull
    public static <E extends IForgeRegistryEntry<E>> DirectSuggestor.Static<E> createSuggestProviderFromRegistry(@Nonnull final IForgeRegistry<E> registry){
        return DirectSuggestor.of(registry.getKeys().stream().map(Object::toString));
    }

    @Nonnull
    public static <E extends IForgeRegistryEntry<E>> DirectSuggestor.Static<E> createSuggestProviderFromRegistry(@Nonnull final IRegistry<?,E> registry){
        return DirectSuggestor.of(registry.getKeys().stream().map(Object::toString));
    }
}
